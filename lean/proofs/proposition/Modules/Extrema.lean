import Maximum
import Avoidance

theorem motzkinPush_max_clear (m : ℕ) (stack : List ℕ)
    (lower : ∀ x ∈ stack, x < m) :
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
      · have helper (l : List ℕ) (hmin : ∀ x ∈ l, x < m)
            (hclear : zhaoTable4BlocksPush m l ≠ true) : l.Pairwise (· ≤ ·) := by
          induction l with
          | nil => exact List.Pairwise.nil
          | cons u l ih =>
            cases l with
            | nil => simp
            | cons v l =>
              have hu : u < m := hmin u (by simp)
              have huv : u ≤ v := le_of_not_gt (fun hlt =>
                hclear ((motzkinGuard_step m u v l).mpr (Or.inr (Or.inl ⟨hlt,hu⟩))))
              have noTail : zhaoTable4BlocksPush m (v::l) ≠ true :=
                fun ht => hclear ((motzkinGuard_step m u v l).mpr (Or.inr (Or.inr ht)))
              have hsort := ih (fun x hx => hmin x (by simp [hx])) noTail
              exact List.pairwise_cons.mpr ⟨fun x hx => by
                rcases List.mem_cons.mp hx with (rfl | hx)
                · exact huv
                · exact huv.trans ((List.pairwise_cons.mp hsort).1 x hx), hsort⟩
        exact helper _ lower h
