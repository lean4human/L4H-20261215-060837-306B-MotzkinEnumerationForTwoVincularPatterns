import InsertionRule

def motzkinLabel : List ℕ → ℕ
  | [] => 1
  | [_] => 2
  | a :: b :: rest => if b < a then motzkinLabel (b :: rest) + 1 else 1

def motzkinInsertAt (M j : ℕ) (word : List ℕ) : List ℕ :=
  word.take j ++ M :: word.drop j

theorem motzkinLabel_positive (word : List ℕ) : 0 < motzkinLabel word := by
  cases word with
  | nil => simp [motzkinLabel]
  | cons a rest =>
    cases rest with
    | nil => simp [motzkinLabel]
    | cons b rest => simp only [motzkinLabel]; split <;> omega

theorem motzkinLabel_bound (word : List ℕ) : motzkinLabel word ≤ word.length + 1 := by
  induction word with
  | nil => simp [motzkinLabel]
  | cons a rest ih =>
    cases rest with
    | nil => simp [motzkinLabel]
    | cons b rest =>
      simp only [motzkinLabel,List.length_cons] at ih ⊢
      split <;> omega

theorem motzkinLabel_prepend_max (M : ℕ) (word : List ℕ) (upper : ∀ a ∈ word, a < M) :
    motzkinLabel (M::word) = motzkinLabel word + 1 := by
  cases word with
  | nil => rfl
  | cons a rest => simp [motzkinLabel, upper a (by simp)]

theorem motzkinLabel_insert (M j : ℕ) (word : List ℕ) (upper : ∀ a ∈ word, a < M)
    (active : j < motzkinLabel word) :
    motzkinLabel (motzkinInsertAt M j word) = if j = 0 then motzkinLabel word + 1 else j := by
  induction word generalizing j with
  | nil =>
    have h : j = 0 := by simpa [motzkinLabel] using active
    subst j
    rfl
  | cons a rest ih =>
    cases j with
    | zero => simpa [motzkinInsertAt] using motzkinLabel_prepend_max M (a::rest) upper
    | succ j =>
      have he : motzkinInsertAt M (j+1) (a::rest) = a :: motzkinInsertAt M j rest := by
        simp [motzkinInsertAt]
      rw [he]
      cases j with
      | zero => simp [motzkinInsertAt,motzkinLabel, show ¬ M < a by have := upper a (by simp); omega]
      | succ j =>
        cases rest with
        | nil => simp [motzkinLabel] at active
        | cons b rest =>
          by_cases hab : b < a
          · have hj : j+1 < motzkinLabel (b::rest) := by
              simp only [motzkinLabel, ite_eq_left hab] at active
              omega
            have hr : ∀ c ∈ b::rest, c < M := fun c hc => upper c (List.mem_cons_of_mem _ hc)
            have hh := ih (j+1) hr hj
            have hcons : motzkinInsertAt M (j+1) (b::rest) =
                b :: motzkinInsertAt M j rest := by simp [motzkinInsertAt]
            rw [hcons] at hh ⊢
            simpa only [motzkinLabel, ite_eq_left hab, Nat.succ_ne_zero, ite_false] using
              congrArg (· + 1) hh
          · simp [motzkinLabel,hab] at active


theorem motzkinLabel_cut (u v : List ℕ) (hu : u ≠ []) (nd : u.Nodup) :
    u.length < motzkinLabel (u ++ v) ↔
      u.reverse.Pairwise (· ≤ ·) ∧
      (∀ x xs b rest, v = x :: xs → u.reverse = b :: rest → x < b) := by
  induction u with
  | nil => simp at hu
  | cons a u ih =>
    cases u with
    | nil =>
      cases v with
      | nil => simp [motzkinLabel]
      | cons x xs =>
        have hpos := motzkinLabel_positive (x :: xs)
        simp only [List.cons_append, List.nil_append, List.length_singleton, motzkinLabel,
          List.reverse_singleton, List.pairwise_singleton, true_and]
        have he :
            (∀ y ys b rest, x :: xs = y :: ys → [a] = b :: rest → y < b) ↔ x < a := by
          constructor
          · intro h
            exact h x xs a [] rfl rfl
          · intro h y ys b rest hxy hab
            simpa [(List.cons.inj hxy).1, (List.cons.inj hab).1] using h
        rw [he]
        by_cases h : x < a
        · simp [h, hpos]
        · simp [h]
    | cons b u =>
      have ht : b :: u ≠ [] := by simp
      obtain ⟨c, cs, hcs⟩ : ∃ c cs, (b :: u).reverse = c :: cs := by
        cases hrev : (b :: u).reverse with
        | nil => exact (ht (List.reverse_eq_nil_iff.mp hrev)).elim
        | cons c cs => exact ⟨c, cs, rfl⟩
      have hab : b ≠ a := by
        intro e
        exact (List.nodup_cons.mp nd).1 (by simp [← e])
      have ordered :
          (a :: b :: u).reverse.Pairwise (· ≤ ·) ↔
            b < a ∧ (b :: u).reverse.Pairwise (· ≤ ·) := by
        simp only [List.pairwise_reverse, List.pairwise_cons]
        constructor
        · rintro ⟨head, tail⟩
          exact ⟨lt_of_le_of_ne (head b (by simp)) hab, tail⟩
        · rintro ⟨hb, head, tail⟩
          refine ⟨?_, head, tail⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hb.le
          · exact (head _ hx).trans hb.le
      have hs :
          (∀ x xs d ds, v = x :: xs → (a :: b :: u).reverse = d :: ds → x < d) ↔
          (∀ x xs d ds, v = x :: xs → (b :: u).reverse = d :: ds → x < d) := by
        simp only [List.reverse_cons (a := a), hcs, List.cons_append, List.cons.injEq]
        constructor
        · intro h x xs d ds hv he
          exact h x xs d (cs ++ [a]) hv ⟨he.1, rfl⟩
        · intro h x xs d ds hv he
          exact h x xs d cs hv ⟨he.1, rfl⟩
      rw [ordered, hs]
      have ih := ih ht (List.nodup_cons.mp nd).2
      simp only [List.cons_append, List.length_cons, motzkinLabel] at ⊢
      by_cases hba : b < a
      · simp only [hba, true_and, ite_true]
        simpa only [List.cons_append, List.length_cons, Nat.add_lt_add_iff_right] using ih
      · simp [hba]
