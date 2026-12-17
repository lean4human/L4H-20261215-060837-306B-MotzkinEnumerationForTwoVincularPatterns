import TreeDecoration

namespace MotzkinTree

abbrev ChainLists (nodes extra : ℕ) :=
  {l : List ℕ // l.length = 2*nodes+1 ∧ l.sum = extra}

abbrev ShapesWithChains (n : ℕ) :=
  Σ k : Fin (n/2+1), {s : BinaryTree Unit // s.numNodes = k.val} × ChainLists k.val (n-2*k.val)

def encode (n : ℕ) (t : {t : MotzkinTree // t.weight = n}) : ShapesWithChains n := by
  have h := t.val.weight_eq
  have ht := t.prop
  let k : Fin (n/2+1) := ⟨t.val.skeleton.numNodes, by omega⟩
  exact ⟨k, ⟨t.val.skeleton, rfl⟩, ⟨t.val.chainLengths, t.val.chainLengths_length, by
    change t.val.chainLengths.sum = n - 2 * t.val.skeleton.numNodes
    omega⟩⟩

noncomputable def weightedEquiv (n : ℕ) : {t : MotzkinTree // t.weight = n} ≃ ShapesWithChains n :=
  Equiv.ofBijective (encode n) (by
    constructor
    · intro t s h
      have e₁ := congrArg (fun x : ShapesWithChains n => x.2.1.val) h
      have e₂ := congrArg (fun x : ShapesWithChains n => x.2.2.val) h
      change t.val.skeleton = s.val.skeleton at e₁
      change t.val.chainLengths = s.val.chainLengths at e₂
      apply Subtype.ext
      rw [← decorate_skeleton t.val, ← decorate_skeleton s.val, e₁, e₂]
    · rintro ⟨k, ⟨b, hb⟩, ⟨l, hl, hs⟩⟩
      let t := decorate b l
      have he : t.skeleton = b := skeleton_decorate _ _
      have hq : t.chainLengths = l := chainLengths_decorate b l (by rw [hb]; exact hl)
      have hw : t.weight = n := by
        rw [weight_eq, he, hq, hb, hs]
        have hk := k.isLt
        omega
      refine ⟨⟨t,hw⟩, ?_⟩
      have hk : (encode n ⟨t,hw⟩).1 = k := by
        apply Fin.ext
        change t.skeleton.numNodes = k.val
        rw [he, hb]
      apply Sigma.ext hk
      cases hk
      apply heq_of_eq
      exact Prod.ext (Subtype.ext he) (Subtype.ext hq))

noncomputable def chainEquiv (k e : ℕ) :
    ChainLists k e ≃ ↥((Finset.univ : Finset (Fin (2*k+1))).finsuppAntidiag e) := by
  classical
  let toFun (a : ChainLists k e) : Fin (2*k+1) → ℕ :=
    fun i => a.val.get (Fin.cast a.prop.1.symm i)
  have toList (a : ChainLists k e) : List.ofFn (toFun a) = a.val := by
    refine List.ext_get (by simp [a.prop.1]) (fun i hi hj => ?_)
    rw [List.get_ofFn]
    rfl
  refine Equiv.ofBijective (fun a => ⟨Finsupp.equivFunOnFinite.symm (toFun a), ?_⟩) ?_
  · apply Finset.mem_finsuppAntidiag.mpr
    exact ⟨by
      change ∑ i, toFun a i = e
      rw [← List.sum_ofFn, toList]
      exact a.prop.2, Finset.subset_univ _⟩
  · constructor
    · intro a b h
      have h := Finsupp.equivFunOnFinite.symm.injective (congrArg Subtype.val h)
      exact Subtype.ext (by rw [← toList a, ← toList b, h])
    · rintro ⟨f, hf⟩
      have he : (List.ofFn f).sum = e := by
        rw [List.sum_ofFn]
        exact (Finset.mem_finsuppAntidiag.mp hf).1
      let a : ChainLists k e := ⟨List.ofFn f, List.length_ofFn, he⟩
      refine ⟨a, Subtype.ext ?_⟩
      apply Finsupp.equivFunOnFinite.injective
      change Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm (toFun a)) = (⇑f : _ → ℕ)
      rw [Equiv.apply_symm_apply]
      exact List.ofFn_inj.mp (toList a)

theorem chainCard (k e : ℕ) : Nat.card (ChainLists k e) = Nat.choose (2*k+e) e := by
  rw [Nat.card_congr (chainEquiv k e), Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose]
  congr 1
  simp

theorem skeletonCard (k : ℕ) : Nat.card {s : BinaryTree Unit // s.numNodes = k} = catalan k := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun _ => BinaryTree.mem_treesOfNumNodesEq.symm)),
    Nat.card_eq_fintype_card, Fintype.card_coe, BinaryTree.treesOfNumNodesEq_card_eq_catalan]

theorem weightedCard (n : ℕ) : Nat.card {t : MotzkinTree // t.weight = n} = zhaoTable4Motzkin n := by
  classical
  let (k : Fin (n/2+1)) : Fintype {s : BinaryTree Unit // s.numNodes = k.val} :=
    Fintype.ofEquiv ↥(BinaryTree.treesOfNumNodesEq k.val)
      (Equiv.subtypeEquivRight (fun _ => BinaryTree.mem_treesOfNumNodesEq))
  let (k : Fin (n/2+1)) : Fintype (ChainLists k.val (n-2*k.val)) :=
    Fintype.ofEquiv _ (chainEquiv k.val (n-2*k.val)).symm
  rw [Nat.card_congr (weightedEquiv n)]
  change Nat.card (Σ k : Fin (n/2+1), _) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  unfold zhaoTable4Motzkin
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    skeletonCard, chainCard, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.mul_comm]
  have hk := k.isLt
  rw [show 2 * k.val + (n - 2*k.val) = n by omega, Nat.choose_symm (by omega : 2*k.val ≤ n)]

end MotzkinTree
