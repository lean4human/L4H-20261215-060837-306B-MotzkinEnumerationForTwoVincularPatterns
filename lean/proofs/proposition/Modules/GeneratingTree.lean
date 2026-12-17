import Labels

open Function Equiv

abbrev MotzkinWords (n : ℕ) := {l : List ℕ // l.Perm (List.range n)}

theorem motzkinOfFn_perm (n : ℕ) (p : Perm (Fin n)) :
    (List.ofFn (fun i => (p i).val)).Perm (List.range n) := by
  have hi : Injective (fun i => (p i).val) := Fin.val_injective.comp p.injective
  apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr hi) List.nodup_range).mpr
  intro a
  rw [List.mem_ofFn, List.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    exact (p i).isLt
  · intro h
    obtain ⟨i,hi⟩ := p.surjective ⟨a,h⟩
    exact ⟨i,congrArg Fin.val hi⟩

noncomputable def motzkinWordEquiv (n : ℕ) : Perm (Fin n) ≃ MotzkinWords n :=
  Equiv.ofBijective (fun p => ⟨_, motzkinOfFn_perm n p⟩) (by
    constructor
    · intro a b h
      ext i
      exact congrFun (List.ofFn_inj.mp (congrArg Subtype.val h)) i
    · rintro ⟨word, hperm⟩
      have size : word.length = n := by simpa using hperm.length_eq
      have nodup := hperm.nodup_iff.mpr List.nodup_range
      let get (i : Fin n) : Fin n :=
        ⟨word.get (Fin.cast size.symm i), List.mem_range.mp
          (hperm.mem_iff.mp (List.getElem_mem (by simp [size])))⟩
      have getInj : Injective get := by
        intro i j h
        apply Fin.ext
        apply nodup.eq_of_getElem_eq (i := i.val) (j := j.val)
          (by rw [size]; exact i.isLt) (by rw [size]; exact j.isLt)
        exact congrArg Fin.val h
      let p := Equiv.ofBijective get ⟨getInj, Finite.surjective_of_injective getInj⟩
      refine ⟨p, Subtype.ext ?_⟩
      refine List.ext_get (by simp [size]) (fun i hi hj => ?_)
      rw [List.get_ofFn]
      rfl)

abbrev MotzkinGoodWords (n : ℕ) :=
  {l : List ℕ // l.Perm (List.range n) ∧ motzkinGood l}

theorem motzkinRange_length {n : ℕ} {word : List ℕ} (h : word.Perm (List.range n)) :
    word.length = n := by simpa using h.length_eq

theorem motzkinRange_upper {n : ℕ} {word : List ℕ} (h : word.Perm (List.range n)) :
    ∀ a ∈ word, a < n :=
  fun _ ha => List.mem_range.mp (h.mem_iff.mp ha)

theorem motzkinRange_insert {n : ℕ} {u v : List ℕ} :
    (u ++ n :: v).Perm (List.range (n + 1)) ↔ (u ++ v).Perm (List.range n) := by
  have hs : (List.range (n+1)).Perm (n :: List.range n) := by
    rw [List.range_succ]
    simpa using (List.perm_middle (a := n) (l₁ := List.range n) (l₂ := []))
  have hp : (u ++ n :: v).Perm (n :: (u ++ v)) := List.perm_middle
  exact ⟨fun h => (List.perm_cons n).mp (hp.symm.trans (h.trans hs)),
    fun h => hp.trans ((h.cons n).trans hs.symm)⟩

theorem motzkinGood_cut {n : ℕ} (u v : List ℕ) (perm : (u ++ v).Perm (List.range n)) :
    motzkinGood (u ++ n :: v) ↔
      motzkinGood (u ++ v) ∧ u.length < motzkinLabel (u ++ v) := by
  cases u with
  | nil =>
    simpa [motzkinLabel_positive] using motzkinGood_prepend_max n v (motzkinRange_upper perm)
  | cons a u =>
    have ha : a < n := motzkinRange_upper perm a (by simp)
    have low : 0 ∈ (a :: u) ++ n :: v := by
      have hm : 0 < n := by omega
      have mem := (motzkinRange_insert.mpr perm).mem_iff.mpr (List.mem_range.mpr (by omega : 0 < n+1))
      exact mem
    have nd := (motzkinRange_insert.mpr perm).nodup_iff.mpr List.nodup_range
    have upper := motzkinRange_upper perm
    rw [motzkinGood_insert_max n 0 (a :: u) v (by simp) low (by omega)
      (fun x hx => ⟨upper x (List.mem_append_left _ hx), Nat.zero_le x⟩)
      (fun x hx => ⟨upper x (List.mem_append_right _ hx), Nat.zero_le x⟩) nd,
      motzkinLabel_cut (a :: u) v (by simp) ((List.nodup_append.mp
        (perm.nodup_iff.mpr List.nodup_range)).1)]

theorem motzkinInsertAt_perm {n j : ℕ} {word : List ℕ} (perm : word.Perm (List.range n)) :
    (motzkinInsertAt n j word).Perm (List.range (n + 1)) :=
  motzkinRange_insert.mpr (by simpa using perm)

theorem motzkinInsertAt_good {n j : ℕ} {word : List ℕ}
    (perm : word.Perm (List.range n)) (good : motzkinGood word)
    (active : j < motzkinLabel word) : motzkinGood (motzkinInsertAt n j word) := by
  have hj : j ≤ word.length := by have := motzkinLabel_bound word; omega
  refine (motzkinGood_cut (word.take j) (word.drop j) (by simpa using perm)).mpr ?_
  simpa [List.length_take, Nat.min_eq_left hj] using And.intro good active

theorem motzkinInsertAt_idxOf {n j : ℕ} {word : List ℕ} (perm : word.Perm (List.range n))
    (hj : j ≤ word.length) : (motzkinInsertAt n j word).idxOf n = j := by
  have hmem : n ∉ word.take j := fun h => by
    have := motzkinRange_upper perm n (List.mem_of_mem_take h)
    omega
  simp [motzkinInsertAt, List.idxOf_append_of_notMem hmem, List.length_take, Nat.min_eq_left hj]

theorem motzkinInsertAt_erase {n j : ℕ} {word : List ℕ} (perm : word.Perm (List.range n)) :
    (motzkinInsertAt n j word).erase n = word := by
  have hmem : n ∉ word.take j := fun h => by
    have := motzkinRange_upper perm n (List.mem_of_mem_take h)
    omega
  simp [motzkinInsertAt, List.erase_append_right _ hmem]

noncomputable def motzkinWordStep (n : ℕ) :
    (Σ w : MotzkinGoodWords n, Fin (motzkinLabel w.val)) ≃ MotzkinGoodWords (n+1) :=
  Equiv.ofBijective (fun ⟨w,j⟩ =>
    ⟨motzkinInsertAt n j w.val, motzkinInsertAt_perm w.prop.1,
      motzkinInsertAt_good w.prop.1 w.prop.2 j.isLt⟩) (by
    constructor
    · rintro ⟨w,i⟩ ⟨v,j⟩ h
      have h : motzkinInsertAt n i w.val = motzkinInsertAt n j v.val := congrArg Subtype.val h
      have he := congrArg (fun l : List ℕ => l.erase n) h
      rw [motzkinInsertAt_erase w.prop.1, motzkinInsertAt_erase v.prop.1] at he
      have : w = v := Subtype.ext he
      subst v
      have hi : i.val ≤ w.val.length := by
        have := motzkinLabel_bound w.val
        have := i.isLt
        omega
      have hj : j.val ≤ w.val.length := by
        have := motzkinLabel_bound w.val
        have := j.isLt
        omega
      have he := congrArg (fun l : List ℕ => l.idxOf n) h
      rw [motzkinInsertAt_idxOf w.prop.1 hi, motzkinInsertAt_idxOf w.prop.1 hj] at he
      obtain rfl : i = j := Fin.ext he
      rfl
    · rintro ⟨w,perm,good⟩
      have hmem := perm.mem_iff.mpr (List.mem_range.mpr (Nat.lt_succ_self n))
      obtain ⟨u,v,rfl⟩ := List.append_of_mem hmem
      have pre := motzkinRange_insert.mp perm
      obtain ⟨old,active⟩ := (motzkinGood_cut u v pre).mp good
      refine ⟨⟨⟨u ++ v, pre, old⟩, ⟨u.length, active⟩⟩, Subtype.ext ?_⟩
      change motzkinInsertAt n u.length (u ++ v) = _
      simp [motzkinInsertAt])
