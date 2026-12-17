import Extrema

theorem motzkinPush_split (x : ℕ) (stack : List ℕ) :
    ∃ keep popped, zhaoTable4Push x stack = (x::keep,popped) ∧ stack = popped ++ keep := by
  induction stack with
  | nil => exact ⟨[],[],rfl,rfl⟩
  | cons a stack ih =>
    by_cases h : zhaoTable4BlocksPush x (a::stack) = true
    · obtain ⟨keep,popped,he,hk⟩ := ih
      exact ⟨keep,a::popped,by simp [zhaoTable4Push,h,he], by simp [hk]⟩
    · have hfalse := Bool.eq_false_iff.mpr h
      exact ⟨a::stack,[],by simp [zhaoTable4Push,hfalse],rfl⟩

theorem motzkinSort_sublist (input stack : List ℕ) :
    stack.Sublist (zhaoTable4Sort input stack) := by
  induction input generalizing stack with
  | nil => simp [zhaoTable4Sort]
  | cons x input ih =>
    obtain ⟨keep,pop,he,hs⟩ := motzkinPush_split x stack
    simp only [zhaoTable4Sort, he]
    rw [hs]
    exact (List.sublist_cons_self _ _).trans (ih _)
      |>.append_left pop

theorem motzkinGuard_of_sublist_descent (x a b : ℕ) (stem rest : List ℕ)
    (h : x < b ∧ b < a ∨ b < a ∧ a < x) :
    zhaoTable4BlocksPush x (stem ++ a :: b :: rest) = true := by
  induction stem with
  | nil => exact (motzkinGuard_step _ _ _ _).mpr (h.elim Or.inl (fun hp => Or.inr (Or.inl hp)))
  | cons f stem ih =>
    cases stem with
    | nil => exact (motzkinGuard_step _ _ _ _).mpr (Or.inr (Or.inr ih))
    | cons g stem => exact (motzkinGuard_step _ _ _ _).mpr (Or.inr (Or.inr ih))

theorem motzkinPush_flush (x a b : ℕ) (stem rest : List ℕ)
    (h : x < b ∧ b < a ∨ b < a ∧ a < x) :
    zhaoTable4Push x (stem ++ a :: b :: rest) =
      ((zhaoTable4Push x (b::rest)).1, (stem ++ [a]) ++ (zhaoTable4Push x (b::rest)).2) := by
  induction stem with
  | nil =>
    have hg := motzkinGuard_of_sublist_descent x a b [] rest h
    change zhaoTable4BlocksPush x (a::b::rest) = true at hg
    simp [zhaoTable4Push, hg]
  | cons y stem ih =>
    have hg := motzkinGuard_of_sublist_descent x a b (y::stem) rest h
    change zhaoTable4BlocksPush x (y :: (stem ++ a :: b :: rest)) = true at hg
    simp only [List.cons_append, zhaoTable4Push, hg, ite_true, ih]

theorem motzkinPush_marker (x a : ℕ) (stem rest : List ℕ) :
    (∃ keep popped, zhaoTable4Push x (stem ++ a :: rest) =
      (keep ++ a :: rest, popped)) ∨
    a ∈ (zhaoTable4Push x (stem ++ a :: rest)).2 := by
  induction stem with
  | nil =>
    by_cases h : zhaoTable4BlocksPush x (a::rest) = true
    · right
      simp only [List.nil_append, zhaoTable4Push, h, ite_true]
      rcases zhaoTable4Push x rest with ⟨keep,pop⟩
      simp
    · left
      exact ⟨[x],[],by simp [zhaoTable4Push,Bool.eq_false_iff.mpr h]⟩
  | cons z stem ih =>
    by_cases h : zhaoTable4BlocksPush x (z :: (stem ++ a :: rest)) = true
    · rcases ih with ⟨keep,pop,he⟩ | ih
      · left
        exact ⟨keep,z::pop,by simp [zhaoTable4Push,h,he]⟩
      · right
        simp only [List.cons_append,zhaoTable4Push,h,ite_true]
        rcases he : zhaoTable4Push x (stem ++ a :: rest) with ⟨keep,pop⟩
        rw [he] at ih
        exact List.mem_cons_of_mem _ ih
    · left
      exact ⟨x::z::stem,[],by simp [zhaoTable4Push,Bool.eq_false_iff.mpr h]⟩
