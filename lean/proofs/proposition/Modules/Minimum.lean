import Target

theorem motzkinGuard_step (x a b : ℕ) (l : List ℕ) :
    zhaoTable4BlocksPush x (a::b::l) = true ↔
      (x < b ∧ b < a) ∨ (b < a ∧ a < x) ∨
        zhaoTable4BlocksPush x (b::l) = true := by
  simp [zhaoTable4BlocksPush, Bool.or_eq_true, or_assoc]

theorem motzkinGuard_sorted (x : ℕ) (l : List ℕ) (ordered : l.Pairwise (· ≤ ·)) :
    zhaoTable4BlocksPush x l = false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      have hab : a ≤ b := (List.pairwise_cons.mp ordered).1 b (by simp)
      exact Bool.eq_false_iff.mpr (fun h => by
        rcases (motzkinGuard_step x a b l).mp h with h | h | h
        · omega
        · omega
        · rw [ih (List.pairwise_cons.mp ordered).2] at h
          contradiction)

theorem motzkinMin_clear (m : ℕ) (stack : List ℕ)
    (lower : ∀ x ∈ stack, m < x) :
    ∃ keep popped,
      zhaoTable4Push m stack = (m::keep,popped) ∧
      stack = popped ++ keep ∧ keep.Pairwise (· ≤ ·) := by
  induction stack with
  | nil => exact ⟨[],[],rfl,rfl,List.Pairwise.nil⟩
  | cons a stack ih =>
    by_cases h : zhaoTable4BlocksPush m (a::stack) = true
    · obtain ⟨keep,popped,hpush,hlist,hord⟩ := ih (fun x hx => lower x (by simp [hx]))
      refine ⟨keep,a::popped,?_,by simp [hlist],hord⟩
      simp [zhaoTable4Push,h,hpush]
    · refine ⟨a::stack,[],?_,rfl,?_⟩
      · have hfalse : zhaoTable4BlocksPush m (a::stack) = false := Bool.eq_false_iff.mpr h
        simp [zhaoTable4Push,hfalse]
      · have helper (l : List ℕ) (hmin : ∀ x ∈ l, m < x)
            (hclear : zhaoTable4BlocksPush m l ≠ true) : l.Pairwise (· ≤ ·) := by
          induction l with
          | nil => exact List.Pairwise.nil
          | cons u l ih =>
            cases l with
            | nil => simp
            | cons v l =>
              have hv : m < v := hmin v (by simp)
              have huv : u ≤ v := le_of_not_gt (fun hlt =>
                hclear ((motzkinGuard_step m u v l).mpr (Or.inl ⟨hv,hlt⟩)))
              have noTail : zhaoTable4BlocksPush m (v::l) ≠ true :=
                fun ht => hclear ((motzkinGuard_step m u v l).mpr (Or.inr (Or.inr ht)))
              have hsort := ih (fun x hx => hmin x (by simp [hx])) noTail
              exact List.pairwise_cons.mpr ⟨fun x hx => by
                rcases List.mem_cons.mp hx with (rfl | hx)
                · exact huv
                · exact huv.trans ((List.pairwise_cons.mp hsort).1 x hx), hsort⟩
        exact helper _ lower h

theorem motzkinPush_preserves_tail (x : ℕ) (above suffix : List ℕ)
    (suffixNonempty : suffix ≠ []) (ordered : suffix.Pairwise (· ≤ ·)) :
    ∃ updated popped, zhaoTable4Push x (above ++ suffix) = (updated ++ suffix,popped) := by
  induction above with
  | nil =>
    cases suffix with
    | nil => contradiction
    | cons a l =>
      exact ⟨[x],[],by simp [zhaoTable4Push,motzkinGuard_sorted _ _ ordered]⟩
  | cons a above ih =>
    by_cases h : zhaoTable4BlocksPush x (a::(above ++ suffix)) = true
    · obtain ⟨updated,popped,he⟩ := ih
      exact ⟨updated,a::popped,by simp [zhaoTable4Push,h,he]⟩
    · have hfalse := Bool.eq_false_iff.mpr h
      exact ⟨x::a::above,[],by simp [zhaoTable4Push,hfalse]⟩

theorem motzkinSort_preserves_tail (input above suffix : List ℕ)
    (nonempty : suffix ≠ []) (ordered : suffix.Pairwise (· ≤ ·)) :
    ∃ before, zhaoTable4Sort input (above ++ suffix) = before ++ suffix := by
  induction input generalizing above with
  | nil => exact ⟨above,rfl⟩
  | cons x input ih =>
    obtain ⟨updated,popped,he⟩ := motzkinPush_preserves_tail x above suffix nonempty ordered
    obtain ⟨before,hout⟩ := ih updated
    exact ⟨popped++before,by simp [zhaoTable4Sort,he,hout,List.append_assoc]⟩
