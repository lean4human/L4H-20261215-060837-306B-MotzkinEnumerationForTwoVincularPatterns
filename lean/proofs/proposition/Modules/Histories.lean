import GeneratingTree

/-- Label minus one is the height. Each insertion raises the height by one or drops it. -/
def motzkinRiseDrop (h k : ℕ) : Prop := k = h + 1 ∨ k < h

def motzkinWalk (h : ℕ) : List ℕ → Prop
  | [] => True
  | k :: ks => motzkinRiseDrop h k ∧ motzkinWalk k ks

theorem motzkinEnd_snoc {h k : ℕ} {xs : List ℕ} :
    (xs ++ [k]).getLastD h = k := by
  induction xs generalizing h with
  | nil => rfl
  | cons a l ih => simpa only [List.cons_append, List.getLastD_cons] using ih (h := a)

theorem motzkinWalk_append {h : ℕ} {xs ys : List ℕ} :
    motzkinWalk h (xs ++ ys) ↔ motzkinWalk h xs ∧ motzkinWalk (xs.getLastD h) ys := by
  induction xs generalizing h with
  | nil => simp [motzkinWalk]
  | cons a l ih =>
    simp only [List.cons_append, motzkinWalk, List.getLastD_cons, ih, and_assoc]

def motzkinNextHeight (h j : ℕ) : ℕ := if j = 0 then h + 1 else j - 1

theorem motzkinNextHeight_spec {h j : ℕ} (hj : j < h + 1) :
    motzkinRiseDrop h (motzkinNextHeight h j) := by
  by_cases hz : j = 0 <;> simp [motzkinNextHeight, motzkinRiseDrop, hz]; omega

theorem motzkinNextHeight_injective {h i j : ℕ} (hi : i < h+1) (hj : j < h+1)
    (e : motzkinNextHeight h i = motzkinNextHeight h j) : i = j := by
  by_cases hz : i = 0 <;> by_cases hw : j = 0 <;>
    simp only [motzkinNextHeight, hz, hw, ite_true, ite_false] at e <;> omega

theorem motzkinNextHeight_exists {h k : ℕ} (step : motzkinRiseDrop h k) :
    ∃ j : Fin (h + 1), motzkinNextHeight h j = k := by
  rcases step with rfl | hlt
  · exact ⟨⟨0, Nat.succ_pos _⟩, rfl⟩
  · exact ⟨⟨k+1, Nat.succ_lt_succ hlt⟩, by simp [motzkinNextHeight]⟩

abbrev MotzkinHistories (n : ℕ) :=
  {l : List ℕ // l.length = n ∧ motzkinWalk 0 l}

noncomputable def motzkinHistoryStep (n : ℕ) :
    (Σ w : MotzkinHistories n, Fin (w.val.getLastD 0 + 1)) ≃ MotzkinHistories (n + 1) :=
  Equiv.ofBijective (fun ⟨w,j⟩ =>
    ⟨w.val ++ [motzkinNextHeight (w.val.getLastD 0) j.val], by
      exact ⟨by simp [w.prop.1],
        motzkinWalk_append.mpr ⟨w.prop.2, motzkinNextHeight_spec j.isLt, trivial⟩⟩⟩) (by
    constructor
    · rintro ⟨w,i⟩ ⟨v,j⟩ e
      have h : w.val ++ [motzkinNextHeight (w.val.getLastD 0) i.val] =
          v.val ++ [motzkinNextHeight (v.val.getLastD 0) j.val] := congrArg Subtype.val e
      obtain ⟨e₁,e₂⟩ := List.append_inj h (w.prop.1.trans v.prop.1.symm)
      obtain rfl : w = v := Subtype.ext e₁
      obtain rfl : i = j := Fin.ext (motzkinNextHeight_injective i.isLt j.isLt (List.singleton_inj.mp e₂))
      rfl
    · rintro ⟨w, hw, walk⟩
      induction w using List.reverseRecOn with
      | nil => simp at hw
      | append_singleton l k _ =>
        obtain ⟨hl, hs⟩ := motzkinWalk_append.mp walk
        have step : motzkinRiseDrop (l.getLastD 0) k := hs.1
        obtain ⟨i,hi⟩ := motzkinNextHeight_exists step
        refine ⟨⟨⟨l, by simpa using hw, hl⟩, i⟩, Subtype.ext ?_⟩
        change l ++ [motzkinNextHeight (l.getLastD 0) i.val] = l ++ [k]
        rw [hi])

noncomputable def motzkinWordHistory (n : ℕ) :
    {e : MotzkinGoodWords n ≃ MotzkinHistories n //
      ∀ w, motzkinLabel w.val = (e w).val.getLastD 0 + 1} := by
  induction n with
  | zero =>
    let e : MotzkinGoodWords 0 ≃ MotzkinHistories 0 :=
      Equiv.ofBijective (fun _ => ⟨[], rfl, trivial⟩) (by
        constructor
        · intro a b _
          apply Subtype.ext
          rw [List.length_eq_zero_iff.mp (motzkinRange_length a.prop.1),
            List.length_eq_zero_iff.mp (motzkinRange_length b.prop.1)]
        · rintro ⟨w,hw,_⟩
          have hn := List.length_eq_zero_iff.mp hw
          subst w
          exact ⟨⟨[], .refl _, by simp [motzkinGood,zhaoTable4Sort,zhaoAvoid231,zhaoBad231]⟩, rfl⟩)
    refine ⟨e, fun w => ?_⟩
    rw [List.length_eq_zero_iff.mp (motzkinRange_length w.prop.1)]
    rfl
  | succ n ih =>
    let changeLabels :
        (Σ w : MotzkinGoodWords n, Fin (motzkinLabel w.val)) ≃
          (Σ w : MotzkinHistories n, Fin (w.val.getLastD 0 + 1)) :=
      Equiv.sigmaCongr ih.val (fun w => finCongr (ih.prop w))
    let e := (motzkinWordStep n).symm.trans (changeLabels.trans (motzkinHistoryStep n))
    refine ⟨e, ?_⟩
    intro w
    obtain ⟨⟨u,j⟩,rfl⟩ := (motzkinWordStep n).surjective w
    have upper := motzkinRange_upper u.prop.1
    have active := j.isLt
    have lab := ih.prop u
    change motzkinLabel (motzkinInsertAt n j.val u.val) = _
    have hEnd : (e (motzkinWordStep n ⟨u,j⟩)).val.getLastD 0 =
        motzkinNextHeight ((ih.val u).val.getLastD 0) j.val := by
      simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, changeLabels]
      exact motzkinEnd_snoc
    rw [motzkinLabel_insert n j u.val upper active, hEnd]
    by_cases hj : j.val = 0 <;> simp [hj, motzkinNextHeight, lab] <;> omega
