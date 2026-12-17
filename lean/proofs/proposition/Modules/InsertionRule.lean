import Insertion
import PairOrder

theorem motzkinSort_insert_descending (M x b : ℕ) (rest v : List ℕ)
    (ordered : (b :: rest).Pairwise (· ≤ ·)) (hxb : x < b) (hb : b < M) :
    zhaoTable4Sort (M :: x :: v) (b :: rest) =
      M :: zhaoTable4Sort (x :: v) (b :: rest) := by
  have hmax : zhaoTable4Push M (b::rest) = (M::b::rest, []) := by
    simp [zhaoTable4Push, motzkinGuard_sorted _ _ ordered]
  have hpush := motzkinPush_flush x M b [] rest (Or.inl ⟨hxb,hb⟩)
  simp only [List.nil_append, List.singleton_append] at hpush
  rw [zhaoTable4Sort,hmax]
  simp only [List.nil_append]
  rw [zhaoTable4Sort,hpush,zhaoTable4Sort]
  rcases zhaoTable4Push x (b::rest) with ⟨keep,popped⟩
  rfl

theorem motzkinSort_insert_ascending (M x b : ℕ) (rest v : List ℕ)
    (ordered : (b :: rest).Pairwise (· ≤ ·)) (hbx : b ≤ x) (hx : x < M) :
    zhaoTable4Sort (x :: v) (M :: b :: rest) =
      zhaoTable4Sort v (x :: M :: b :: rest) := by
  have noTail := motzkinGuard_sorted x _ ordered
  have noBlock : zhaoTable4BlocksPush x (M::b::rest) = false :=
    Bool.eq_false_iff.mpr (fun h => by
      rcases (motzkinGuard_step x M b rest).mp h with h | h | h
      · omega
      · omega
      · rw [noTail] at h
        contradiction)
  simp [zhaoTable4Sort, zhaoTable4Push, noBlock]

theorem motzkinInsert_shape (M low : ℕ) (u v : List ℕ)
    (hun : u ≠ []) (minHere : low ∈ u ++ M :: v) (ltMax : low < M)
    (hu : ∀ x ∈ u, x < M ∧ low ≤ x)
    (hv : ∀ x ∈ v, x < M ∧ low ≤ x)
    (nodup : (u ++ M :: v).Nodup)
    (valid : motzkinGood (u ++ M :: v)) :
    (u.reverse.Pairwise (· ≤ ·)) ∧
      (∀ x xs b rest, v = x::xs → u.reverse = b::rest → x < b) := by
  have hbounds (x : ℕ) (hx : x ∈ (motzkinScan u []).1) : x < M ∧ low ≤ x := by
    apply hu
    simpa only [List.append_nil] using
      (motzkinScan_perm u []).mem_iff.mp (List.mem_append_right _ hx)
  obtain ⟨asc,popped,hp,hs,hord⟩ :=
    motzkinPush_max_clear M _ (fun x hx => (hbounds x hx).1)
  have orderM := motzkinMaximum_before_min M low u v popped asc hun minHere ltMax hu hv nodup hp hs
  have he : zhaoTable4Sort (u ++ M :: v) [] =
      ((motzkinScan u []).2 ++ popped) ++ zhaoTable4Sort v (M::asc) := by
    rw [motzkinScan_sort, zhaoTable4Sort, hp, List.append_assoc]
  have empty : (motzkinScan u []).2 ++ popped = [] := by
    by_contra hn
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hn
    have haU : a ∈ u := by
      rcases List.mem_append.mp ha with hout | hpopped
      · simpa only [List.append_nil] using
          (motzkinScan_perm u []).mem_iff.mp (List.mem_append_left _ hout)
      · exact (by
          have hm := (motzkinScan_perm u []).mem_iff.mp
            (List.mem_append_right _ (hs ▸ List.mem_append_left _ hpopped))
          simpa using hm)
    have hne : a ≠ low := by
      intro h
      subst a
      have memRest : low ∈ zhaoTable4Sort v (M::asc) := orderM.subset (by simp)
      have hd := (motzkinSort_perm (u ++ M::v) []).nodup_iff.mpr
        (by simpa only [List.append_nil] using nodup)
      rw [he] at hd
      exact (List.nodup_append.mp hd).2.2 _ ha _ memRest rfl
    apply valid
    refine ⟨a,M,low,?_,(hu a haU).1,lt_of_le_of_ne (hu a haU).2 hne.symm⟩
    rw [he]
    exact (List.singleton_sublist.mpr ha).append orderM
  obtain ⟨hout, hpopped⟩ := List.append_eq_nil_iff.mp empty
  have hreverse : (motzkinScan u []).1 = u.reverse := by
    simpa only [List.append_nil] using motzkinScan_no_pops u [] hout
  have hasc : asc = u.reverse := by simpa only [hpopped, List.nil_append, hreverse] using hs.symm
  refine ⟨hasc ▸ hord, fun x xs b rest hxs hrs => ?_⟩
  by_contra! hbx
  have hb : b < M := by
    apply (hu b ?_).1
    have hb : b ∈ u.reverse := by rw [hrs]; simp
    simpa only [List.mem_reverse] using hb
  have hx : x < M := (hv x (by simp [hxs])).1
  have hlow : low < x := by
    have mle := (hv x (by simp [hxs])).2
    by_contra! h
    have e : low = x := by omega
    -- If the next entry is the minimum, the nonempty preceding word places b above it in value.
    have hbu : b ∈ u := List.mem_reverse.mp (by rw [hrs]; simp)
    have hbmin := (hu b hbu).2
    have hne := (List.nodup_append.mp nodup).2.2 b hbu x (by simp [hxs])
    exact hne (by omega)
  have hstack : zhaoTable4Sort v (M::asc) = zhaoTable4Sort xs (x::M::b::rest) := by
    rw [hxs, hasc, hrs]
    exact motzkinSort_insert_ascending M x b rest xs (by simpa [hasc,hrs] using hord) hbx hx

  have order : [M,low].Sublist (zhaoTable4Sort xs (x::M::b::rest)) := by
    rwa [hstack] at orderM
  have front : [x,M].Sublist (zhaoTable4Sort xs (x::M::b::rest)) :=
    ((List.nil_sublist (b::rest)).cons_cons M |>.cons_cons x).trans (motzkinSort_sublist _ _)
  have distinct := (motzkinSort_perm (u ++ M::v) []).nodup_iff.mpr
    (by simpa only [List.append_nil] using nodup)
  rw [he,hstack] at distinct
  have subsequence := motzkinPair_merge (List.nodup_append.mp distinct).2.1 front order
  apply valid
  refine ⟨x,M,low,?_,hx,hlow⟩
  rw [he,hstack]
  exact subsequence.trans (List.sublist_append_right _ _)

theorem motzkinSort_active_insertion (M : ℕ) (u v : List ℕ) (hun : u ≠ [])
    (upper : ∀ x ∈ u, x < M)
    (ordered : u.reverse.Pairwise (· ≤ ·))
    (step : ∀ x xs b rest, v = x::xs → u.reverse = b::rest → x < b) :
    zhaoTable4Sort (u ++ M::v) [] = M :: zhaoTable4Sort (u ++ v) [] := by
  have scan : motzkinScan u [] = (u.reverse,[]) := by
    apply motzkinScan_input_ordered u [] (by simpa using ordered) |> fun h => ?_
    simpa only [List.append_nil] using h
  rw [motzkinScan_sort u (M::v) [], motzkinScan_sort u v [], scan]
  simp only [List.nil_append]
  cases hs : u.reverse with
  | nil => exact (hun (List.reverse_eq_nil_iff.mp hs)).elim
  | cons b rest =>
    have hb : b < M := upper b (List.mem_reverse.mp (by rw [hs]; simp))
    cases v with
    | nil =>
      have ha : zhaoTable4Push M (b::rest) = (M::b::rest, []) := by
        simp [zhaoTable4Push,motzkinGuard_sorted _ _ (hs ▸ ordered)]
      change zhaoTable4Sort (M::[]) (b::rest) = _
      simp [zhaoTable4Sort,ha]
    | cons x xs =>
      exact motzkinSort_insert_descending M x b rest xs (hs ▸ ordered) (step _ _ _ _ rfl hs) hb

theorem motzkinGood_insert_max (M low : ℕ) (u v : List ℕ) (hun : u ≠ [])
    (minHere : low ∈ u ++ M :: v) (ltMax : low < M)
    (hu : ∀ x ∈ u, x < M ∧ low ≤ x)
    (hv : ∀ x ∈ v, x < M ∧ low ≤ x)
    (distinct : (u ++ M :: v).Nodup) :
    motzkinGood (u ++ M :: v) ↔ motzkinGood (u ++ v) ∧
      u.reverse.Pairwise (· ≤ ·) ∧
      (∀ x xs b rest, v = x::xs → u.reverse = b::rest → x < b) := by
  have hmax : ∀ x ∈ zhaoTable4Sort (u ++ v) [], x ≤ M := by
    intro x hx
    have hm : x ∈ u ++ v := by
      simpa only [List.append_nil] using (motzkinSort_perm (u ++ v) []).mem_iff.mp hx
    rcases List.mem_append.mp hm with hl | hr
    · exact (hu x hl).1.le
    · exact (hv x hr).1.le
  have transfer (ordered : u.reverse.Pairwise (· ≤ ·))
      (step : ∀ x xs b rest, v = x::xs → u.reverse = b::rest → x < b) :
      motzkinGood (u ++ M :: v) ↔ motzkinGood (u ++ v) := by
    unfold motzkinGood
    rw [motzkinSort_active_insertion M u v hun (fun x hx => (hu x hx).1) ordered step]
    exact motzkinAvoid_first_max M _ hmax
  constructor
  · intro h
    obtain ⟨ordered,step⟩ := motzkinInsert_shape M low u v hun minHere ltMax hu hv distinct h
    exact ⟨(transfer ordered step).mp h,ordered,step⟩
  · rintro ⟨h,ordered,step⟩
    exact (transfer ordered step).mpr h
