import Minimum

theorem motzkinPush_perm (x : ℕ) (l : List ℕ) :
    ((zhaoTable4Push x l).2 ++ (zhaoTable4Push x l).1).Perm (x :: l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : zhaoTable4BlocksPush x (a::l) = true
    · obtain ⟨keep,popped⟩ := zhaoTable4Push x l
      simp only [*, List.cons_append, zhaoTable4Push, ite_true] at ih ⊢
      exact (ih.cons a).trans (List.Perm.swap x a l)
    · simp [zhaoTable4Push, Bool.eq_false_iff.mpr h]

theorem motzkinSort_perm (input stack : List ℕ) :
    (zhaoTable4Sort input stack).Perm (input ++ stack) := by
  induction input generalizing stack with
  | nil => simp [zhaoTable4Sort]
  | cons x input ih =>
    rcases he : zhaoTable4Push x stack with ⟨keep,popped⟩
    have hp := motzkinPush_perm x stack
    rw [he] at hp
    simp only [zhaoTable4Sort, he, List.cons_append]
    apply ((ih keep).append_left popped).trans
    calc
      List.Perm (popped ++ (input ++ keep)) (input ++ (popped ++ keep)) := by simpa only [List.append_assoc] using
        (List.Perm.append_right keep (List.perm_append_comm (l₁ := popped) (l₂ := input)))
      List.Perm _ (input ++ x :: stack) := hp.append_left input
      List.Perm _ (x :: (input ++ stack)) := List.perm_middle

theorem motzkinGuard_append_max (x m : ℕ) (stack : List ℕ)
    (upper : ∀ a ∈ stack, a ≤ m) :
    zhaoTable4BlocksPush x (stack ++ [m]) = zhaoTable4BlocksPush x stack := by
  induction stack with
  | nil => rfl
  | cons a stack ih =>
    cases stack with
    | nil =>
      have ha := upper a (by simp)
      simp [zhaoTable4BlocksPush, show ¬ m < a by omega]
    | cons b stack =>
      have ht := ih (fun c hc => upper c (List.mem_cons_of_mem _ hc))
      change (decide (x < b ∧ b < a) || decide (b < a ∧ a < x) ||
          zhaoTable4BlocksPush x ((b::stack) ++ [m])) =
        (decide (x < b ∧ b < a) || decide (b < a ∧ a < x) ||
          zhaoTable4BlocksPush x (b::stack))
      rw [ht]

theorem motzkinPush_append_max (x m : ℕ) (stack : List ℕ)
    (upper : ∀ a ∈ stack, a ≤ m) :
    zhaoTable4Push x (stack ++ [m]) =
      ((zhaoTable4Push x stack).1 ++ [m], (zhaoTable4Push x stack).2) := by
  induction stack with
  | nil => rfl
  | cons a stack ih =>
    have guard := motzkinGuard_append_max x m (a::stack) upper
    have ht := ih (fun c hc => upper c (List.mem_cons_of_mem _ hc))
    simp only [List.cons_append] at guard ⊢
    simp only [zhaoTable4Push]
    rw [guard]
    split
    · rw [ht]
    · rfl

theorem motzkinSort_append_max (input stack : List ℕ) (m : ℕ)
    (upper : ∀ a ∈ input ++ stack, a ≤ m) :
    zhaoTable4Sort input (stack ++ [m]) = zhaoTable4Sort input stack ++ [m] := by
  induction input generalizing stack with
  | nil => rfl
  | cons x input ih =>
    have hstack : ∀ a ∈ stack, a ≤ m :=
      fun a ha => upper a (List.mem_append_right _ ha)
    have h := motzkinPush_append_max x m stack hstack
    rcases he : zhaoTable4Push x stack with ⟨keep,popped⟩
    have hp := motzkinPush_perm x stack
    rw [he] at h hp
    have hnew (a : ℕ) (ha : a ∈ input ++ keep) : a ≤ m := by
      rcases List.mem_append.mp ha with hin | hkeep
      · exact upper a (List.mem_append_left _ (List.mem_cons_of_mem _ hin))
      · rcases List.mem_cons.mp (hp.mem_iff.mp (List.mem_append_right _ hkeep)) with he | hst
        · subst a
          exact upper x (by simp)
        · exact hstack _ hst
    rw [zhaoTable4Sort, zhaoTable4Sort, h, he]
    change popped ++ zhaoTable4Sort input (keep ++ [m]) =
      (popped ++ zhaoTable4Sort input keep) ++ [m]
    rw [ih keep hnew, List.append_assoc]
