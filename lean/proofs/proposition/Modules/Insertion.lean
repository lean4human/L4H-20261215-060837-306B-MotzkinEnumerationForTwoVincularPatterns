import OutputOrder

def motzkinGood (word : List ℕ) : Prop := zhaoAvoid231 (zhaoTable4Sort word [])

theorem motzkinAvoid_first_max (M : ℕ) (word : List ℕ) (upper : ∀ x ∈ word, x ≤ M) :
    zhaoAvoid231 (M :: word) ↔ zhaoAvoid231 word := by
  constructor
  · exact zhaoAvoid_sublist (List.sublist_cons_self _ _)
  · intro hw
    rintro ⟨a,b,c,h,h1,h2⟩
    rcases List.sublist_cons_iff.mp h with h | ⟨tail, htail, hs⟩
    · exact hw ⟨a,b,c,h,h1,h2⟩
    · have ha : a = M := (List.cons.inj htail).1
      have hb : b ∈ word := ((List.cons.inj htail).2 ▸ hs).subset (by simp)
      exact (not_lt_of_ge (upper b hb)) (ha ▸ h1)

theorem motzkinAvoid_last_max (M : ℕ) (word : List ℕ) (upper : ∀ x ∈ word, x ≤ M) :
    zhaoAvoid231 (word ++ [M]) ↔ zhaoAvoid231 word := by
  constructor
  · exact zhaoAvoid_sublist (List.sublist_append_left _ _)
  · intro hw
    rintro ⟨a,b,c,h,h1,h2⟩
    obtain ⟨left,right,he,hl,hr⟩ := List.sublist_append_iff.mp h
    have hr' : right = [] ∨ right = [M] := by simpa [List.sublist_cons_iff] using hr
    rcases hr' with rfl | rfl
    · simp only [List.append_nil] at he
      exact hw ⟨a,b,c,he.symm ▸ hl,h1,h2⟩
    · have hlast : c = M := by
        have he' := congrArg List.getLast? he
        simpa using he'
      have ha : a ∈ word := by
        apply hl.subset
        have hm : a ∈ left ++ [M] := he ▸ (by simp)
        exact (List.mem_append.mp hm).resolve_right (by
          simp only [List.mem_singleton]
          omega)
      exact (not_lt_of_ge (upper a ha)) (hlast ▸ h2)

theorem motzkinGood_prepend_max (M : ℕ) (word : List ℕ) (upper : ∀ x ∈ word, x < M) :
    motzkinGood (M::word) ↔ motzkinGood word := by
  change zhaoAvoid231 (zhaoTable4Sort word [M]) ↔ _
  have h := motzkinSort_append_max word [] M (by simpa using fun x hx => (upper x hx).le)
  rw [List.nil_append] at h
  rw [h]
  apply motzkinAvoid_last_max
  intro x hx
  exact (upper x (by simpa using (motzkinSort_perm word []).mem_iff.mp hx)).le

theorem motzkinInput_last_min (low : ℕ) (u : List ℕ)
    (fresh : ∀ x ∈ u, low < x) :
    ∃ top rest, (motzkinScan u []).1 = top ++ rest ∧
      (zhaoTable4Push low (motzkinScan u []).1).1 = low :: rest ∧
      (zhaoTable4Push low (motzkinScan u []).1).2 = top ∧
      (low :: rest).Pairwise (· ≤ ·) := by
  let stack := (motzkinScan u []).1
  have lower (x : ℕ) (hx : x ∈ stack) : low < x := by
    apply fresh
    simpa only [List.append_nil] using
      (motzkinScan_perm u []).mem_iff.mp (List.mem_append_right _ hx)
  obtain ⟨keep,pop,he,hcut,hsort⟩ := motzkinMin_clear low stack lower
  refine ⟨pop,keep,hcut,congrArg Prod.fst he,congrArg Prod.snd he, ?_⟩
  exact List.pairwise_cons.mpr ⟨fun x hx => (lower x (hcut ▸ List.mem_append_right _ hx)).le,hsort⟩

theorem motzkinMaximum_before_min (M low : ℕ) (u v popped asc : List ℕ)
    (hun : u ≠ []) (minHere : low ∈ u ++ M :: v) (ltMax : low < M)
    (hu : ∀ x ∈ u, x < M ∧ low ≤ x)
    (hv : ∀ x ∈ v, x < M ∧ low ≤ x)
    (nodup : (u ++ M :: v).Nodup)
    (hp : zhaoTable4Push M (motzkinScan u []).1 = (M :: asc, popped))
    (hs : (motzkinScan u []).1 = popped ++ asc) :
    [M,low].Sublist (zhaoTable4Sort v (M::asc)) := by
  have ascNe : asc ≠ [] := by
    have prop := motzkinPush_not_empty M (motzkinScan u []).1
      (motzkinScan_not_empty u [] (Or.inl hun))
    simpa [hp] using prop
  rcases List.mem_append.mp minHere with hpre | hpost
  · rcases List.mem_iff_append.mp hpre with ⟨u1,u2,rfl⟩
    have fresh (x : ℕ) (hx : x ∈ u1) : low < x := by
      have hu1 : (u1 ++ low :: u2).Nodup := List.Nodup.sublist
        (List.sublist_append_left _ _) nodup
      have hne : x ≠ low := (List.nodup_append.mp hu1).2.2 x hx low (by simp)
      exact lt_of_le_of_ne (hu x (List.mem_append_left _ hx)).2 (Ne.symm hne)
    obtain ⟨above,rest,hstack,hord⟩ := motzkinScan_min_suffix u1 u2 low fresh
    obtain ⟨top,out,hkeep⟩ := motzkinPush_preserves_tail M above (low::rest) (by simp) hord
    rw [← hstack, hp, Prod.mk.injEq] at hkeep
    have hm : low ∈ asc := by
      have hl : low ∈ top ++ low :: rest := by simp
      rw [← hkeep.1] at hl
      exact (List.mem_cons.mp hl).resolve_left (Nat.ne_of_lt ltMax)
    exact ((List.singleton_sublist.mpr hm).cons_cons M).trans (motzkinSort_sublist _ _)
  · have hl : low ∈ v := (List.mem_cons.mp hpost).resolve_left (Nat.ne_of_lt ltMax)
    cases asc with
    | nil => contradiction
    | cons b rest =>
      have hb : b ∈ u := by
        have hm : b ∈ (motzkinScan u []).1 := hs ▸ List.mem_append_right _ (by simp)
        simpa only [List.append_nil] using
          (motzkinScan_perm u []).mem_iff.mp (List.mem_append_right _ hm)
      have hne : b ≠ low := (List.nodup_append.mp nodup).2.2 b hb low (List.mem_cons_of_mem _ hl)
      have hab : low < b := lt_of_le_of_ne (hu b hb).2 hne.symm
      exact motzkinSort_before_min M b low v [] rest hab (hu b hb).1 hl
