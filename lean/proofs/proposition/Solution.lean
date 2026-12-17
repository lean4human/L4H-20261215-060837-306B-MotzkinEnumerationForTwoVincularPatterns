import Target
import CountTrees

theorem motzkinGoodWordsCard (n : ℕ) :
    Nat.card (MotzkinGoodWords n) = zhaoTable4SortingClassSize n := by
  let p (π : Equiv.Perm (Fin n)) :=
    zhaoTable4Has231 (zhaoTable4Sort (List.ofFn (fun i => (π i).val)) []) = false
  let middle : {w : MotzkinWords n // motzkinGood w.val} ≃ MotzkinGoodWords n :=
    { toFun := fun w => ⟨w.val.val, w.val.prop, w.prop⟩
      invFun := fun w => ⟨⟨w.val, w.prop.1⟩, w.prop.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have e : {π // p π} ≃ MotzkinGoodWords n :=
    ((motzkinWordEquiv n).subtypeEquiv (fun π =>
      zhaoContains_false_iff (zhaoTable4Sort (List.ofFn (fun i => (π i).val)) []))).trans middle
  have : DecidablePred p := fun _ => inferInstanceAs (Decidable (_ = false))
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_subtype p]
  unfold zhaoTable4SortingClassSize
  congr 1
  ext π
  simp [p]

theorem wishpool_solution : wishpool_target_prop := by
  intro n _
  rw [← motzkinGoodWordsCard, Nat.card_congr (motzkinWordHistory n).val,
    Nat.card_congr (MotzkinTree.historyEquiv n).symm, MotzkinTree.weightedCard]
