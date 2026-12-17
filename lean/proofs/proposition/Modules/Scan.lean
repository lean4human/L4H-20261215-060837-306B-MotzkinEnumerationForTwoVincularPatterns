import StackCut

def motzkinScan : List ℕ → List ℕ → List ℕ × List ℕ
  | [], stack => (stack, [])
  | x :: input, stack =>
    let (mid, pop) := zhaoTable4Push x stack
    let (final, out) := motzkinScan input mid
    (final, pop ++ out)

theorem motzkinScan_sort (u v stack : List ℕ) :
    zhaoTable4Sort (u ++ v) stack =
      (motzkinScan u stack).2 ++ zhaoTable4Sort v (motzkinScan u stack).1 := by
  induction u generalizing stack with
  | nil => simp [motzkinScan]
  | cons a u ih =>
    rcases h : zhaoTable4Push a stack with ⟨mid,pop⟩
    rcases he : motzkinScan u mid with ⟨final,out⟩
    simp only [List.cons_append, zhaoTable4Sort, motzkinScan, h, he]
    rw [ih mid, he, List.append_assoc]

theorem motzkinScan_perm (input stack : List ℕ) :
    ((motzkinScan input stack).2 ++ (motzkinScan input stack).1).Perm (input ++ stack) := by
  have he := motzkinScan_sort input [] stack
  rw [List.append_nil, zhaoTable4Sort] at he
  rw [← he]
  exact motzkinSort_perm input stack

theorem motzkinScan_no_pops (input stack : List ℕ) :
    (motzkinScan input stack).2 = [] → (motzkinScan input stack).1 = input.reverse ++ stack := by
  induction input generalizing stack with
  | nil => simp [motzkinScan]
  | cons a input ih =>
    rcases he : zhaoTable4Push a stack with ⟨mid,pop⟩
    rcases hf : motzkinScan input mid with ⟨final,out⟩
    simp only [motzkinScan, he, hf, List.append_eq_nil_iff]
    rintro ⟨rfl, rfl⟩
    obtain ⟨keep, popped, hp, hk⟩ := motzkinPush_split a stack
    rw [he, Prod.mk.injEq] at hp
    obtain ⟨rfl, rh⟩ := hp
    have hkeep : keep = stack := by simpa [← rh] using hk.symm
    subst keep
    have hi := ih (a :: stack)
    rw [hf] at hi
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hi rfl

theorem motzkinScan_input_ordered (input stack : List ℕ)
    (ordered : (input.reverse ++ stack).Pairwise (· ≤ ·)) :
    motzkinScan input stack = (input.reverse ++ stack, []) := by
  induction input generalizing stack with
  | nil => simp [motzkinScan]
  | cons a input ih =>
    have ord : (input.reverse ++ a::stack).Pairwise (· ≤ ·) := by
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using ordered
    have hstack : stack.Pairwise (· ≤ ·) :=
      (List.pairwise_append.mp ord).2.1.tail
    have he : zhaoTable4Push a stack = (a::stack,[]) := by
      cases stack with
      | nil => rfl
      | cons b stack => simp [zhaoTable4Push,motzkinGuard_sorted _ _ hstack]
    simp [motzkinScan, he, ih _ ord, List.append_assoc]

theorem motzkinPush_not_empty (x : ℕ) (stack : List ℕ) (hne : stack ≠ []) :
    (zhaoTable4Push x stack).1.tail ≠ [] := by
  induction stack with
  | nil => contradiction
  | cons a stack ih =>
    cases stack with
    | nil => simp [zhaoTable4Push,zhaoTable4BlocksPush]
    | cons b stack =>
      exact fun h => by
        by_cases hg : zhaoTable4BlocksPush x (a::b::stack) = true
        · have h' := ih (by simp)
          exact h' (by simpa [zhaoTable4Push,hg] using h)
        · simp [zhaoTable4Push,Bool.eq_false_iff.mpr hg] at h

theorem motzkinScan_not_empty (u stack : List ℕ) (h : u ≠ [] ∨ stack ≠ []) :
    (motzkinScan u stack).1 ≠ [] := by
  induction u generalizing stack with
  | nil => simpa [motzkinScan] using h
  | cons x u ih =>
    obtain ⟨keep,pop,he,_⟩ := motzkinPush_split x stack
    simpa only [motzkinScan,he] using ih (x::keep) (Or.inr (by simp))
