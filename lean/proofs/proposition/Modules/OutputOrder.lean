import Scan

theorem motzkinSort_before_min (a b low : ℕ) (input stem rest : List ℕ)
    (lower : low < b) (descent : b < a) (later : low ∈ input) :
    [a,low].Sublist (zhaoTable4Sort input (stem ++ a :: b :: rest)) := by
  induction input generalizing stem with
  | nil => simp at later
  | cons x input ih =>
    by_cases hx : x = low
    · subst x
      rw [zhaoTable4Sort, motzkinPush_flush low a b stem rest (Or.inl ⟨lower,descent⟩)]
      obtain ⟨keep,pop,he,_⟩ := motzkinPush_split low (b::rest)
      rw [he]
      change [a,low].Sublist (((stem ++ [a]) ++ pop) ++ zhaoTable4Sort input (low :: keep))
      have ha : a ∈ (stem ++ [a]) ++ pop := by simp
      have hm : low ∈ zhaoTable4Sort input (low::keep) :=
        (motzkinSort_sublist input (low::keep)).subset (by simp)
      exact (List.singleton_sublist.mpr ha).append (List.singleton_sublist.mpr hm)
    · have laterTail : low ∈ input := (List.mem_cons.mp later).resolve_left (Ne.symm hx)
      obtain ⟨keep,popped,he,_⟩ := motzkinPush_split x (stem ++ a::b::rest)
      rw [zhaoTable4Sort, he]
      change [a, low].Sublist (popped ++ zhaoTable4Sort input (x :: keep))
      rcases motzkinPush_marker x a stem (b::rest) with hstay | hpop
      · obtain ⟨front, out, hkeep⟩ := hstay
        rw [he, Prod.mk.injEq] at hkeep
        rw [hkeep.1]
        exact (ih front laterTail).trans (List.sublist_append_right _ _)
      · have hl : low ∈ zhaoTable4Sort input (x::keep) :=
          (motzkinSort_perm input (x::keep)).mem_iff.mpr (List.mem_append_left _ laterTail)
        rw [he] at hpop
        exact (List.singleton_sublist.mpr hpop).append (List.singleton_sublist.mpr hl)

theorem motzkinScan_preserves_tail (input above suffix : List ℕ)
    (nonempty : suffix ≠ []) (ordered : suffix.Pairwise (· ≤ ·)) :
    ∃ front, (motzkinScan input (above ++ suffix)).1 = front ++ suffix := by
  induction input generalizing above with
  | nil => exact ⟨above,rfl⟩
  | cons x input ih =>
    obtain ⟨keep,pop,he⟩ := motzkinPush_preserves_tail x above suffix nonempty ordered
    obtain ⟨front,hf⟩ := ih keep
    exact ⟨front, by simp [motzkinScan,he,hf]⟩

theorem motzkinScan_min_suffix (u v : List ℕ) (low : ℕ)
    (fresh : ∀ x ∈ u, low < x) :
    ∃ above rest, (motzkinScan (u ++ low :: v) []).1 = above ++ low :: rest ∧
      (low :: rest).Pairwise (· ≤ ·) := by
  have split (u v stack : List ℕ) :
      (motzkinScan (u ++ v) stack).1 = (motzkinScan v (motzkinScan u stack).1).1 := by
    induction u generalizing stack with
    | nil => rfl
    | cons x u ih =>
      rw [List.cons_append, motzkinScan, motzkinScan]
      rcases he : zhaoTable4Push x stack with ⟨mid,pop⟩
      rcases hf : motzkinScan u mid with ⟨final,out⟩
      simpa only [hf] using ih (stack := mid)
  rw [split u (low::v) []]
  let stack := (motzkinScan u []).1
  have hbounds (x : ℕ) (hx : x ∈ stack) : low < x := by
    apply fresh
    simpa only [List.append_nil] using
      (motzkinScan_perm u []).mem_iff.mp (List.mem_append_right _ hx)
  obtain ⟨keep, pop, he, hcut, hsort⟩ := motzkinMin_clear low stack hbounds
  have hfull : (low::keep).Pairwise (· ≤ ·) :=
    List.pairwise_cons.mpr ⟨fun x hx => (hbounds x (hcut ▸ List.mem_append_right _ hx)).le,hsort⟩
  change ∃ above rest, (motzkinScan (low::v) stack).1 = above ++ low :: rest ∧ _
  obtain ⟨above, h⟩ := motzkinScan_preserves_tail v [] (low::keep) (by simp) hfull
  exact ⟨above, keep, by simpa [motzkinScan, he] using h, hfull⟩
