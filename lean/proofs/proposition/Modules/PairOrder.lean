import OutputOrder

theorem motzkinPair_split {a b : ℕ} {word : List ℕ} (h : [a,b].Sublist word) :
    ∃ u v, word = u ++ b :: v ∧ a ∈ u := by
  obtain ⟨front, back, eq, ha, hb⟩ := List.cons_sublist_iff.mp h
  obtain ⟨left, right, hback⟩ := List.mem_iff_append.mp (List.singleton_sublist.mp hb)
  exact ⟨front ++ left,right,by rw [eq,hback,List.append_assoc],List.mem_append_left _ ha⟩

theorem motzkinPair_merge {a b c : ℕ} {word : List ℕ} (hd : word.Nodup)
    (hab : [a,b].Sublist word) (hbc : [b,c].Sublist word) :
    [a,b,c].Sublist word := by
  obtain ⟨u,v,he,ha⟩ := motzkinPair_split hab
  obtain ⟨front,back,he',hb,hc⟩ := List.cons_sublist_iff.mp hbc
  obtain ⟨l,r,hs⟩ := List.mem_iff_append.mp hb
  have split : u ++ b :: v = l ++ b :: (r ++ back) := by
    rw [← he,he',hs,List.append_assoc,List.cons_append]
  have hu : b ∉ u := by
    intro hm
    rw [he] at hd
    exact (List.nodup_append.mp hd).2.2 b hm b (by simp) rfl
  have hv : b ∉ v := by
    rw [he] at hd
    exact (List.nodup_cons.mp (List.nodup_append.mp hd).2.1).1
  have hsplit := (List.append_cons_inj_of_notMem hu hv).mp split
  rw [hsplit.2.2] at he
  rw [he]
  exact (List.singleton_sublist.mpr ha).append
    ((hc.trans (List.sublist_append_right r back)).cons_cons b)
