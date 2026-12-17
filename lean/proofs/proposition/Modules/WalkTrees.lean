import Histories

inductive MotzkinTree
  | leaf
  | unary (child : MotzkinTree)
  | binary (left right : MotzkinTree)
  deriving DecidableEq

namespace MotzkinTree

def weight : MotzkinTree → ℕ
  | leaf => 0
  | unary t => t.weight + 1
  | binary l r => l.weight + r.weight + 2

def heights : MotzkinTree → List ℕ
  | leaf => []
  | unary t => 1 :: t.heights.map Nat.succ
  | binary l r => 1 :: (l.heights.map Nat.succ ++ 0 :: r.heights)

theorem heights_length (t : MotzkinTree) : t.heights.length = t.weight := by
  induction t <;> simp [heights, weight, *]
  omega

private theorem walk_shift (h : ℕ) (xs : List ℕ) :
    motzkinWalk (h+1) (xs.map Nat.succ) ↔ motzkinWalk h xs := by
  induction xs generalizing h with
  | nil => simp [motzkinWalk]
  | cons k ks ih =>
    simp only [List.map_cons, motzkinWalk, ih, motzkinRiseDrop]
    constructor <;> rintro ⟨step, tail⟩ <;> exact ⟨by omega, tail⟩

private theorem rising_to_zero (xs : List ℕ) :
    motzkinWalk 1 (xs.map Nat.succ ++ [0]) ↔ motzkinWalk 0 xs := by
  rw [motzkinWalk_append, walk_shift]
  have positive : 0 < (xs.map Nat.succ).getLastD 1 := by
    induction xs using List.reverseRecOn with
    | nil => decide
    | append_singleton l k _ => simp only [List.map_append, List.map_cons, List.map_nil,
        motzkinEnd_snoc, Nat.succ_pos]
  simp only [motzkinWalk, motzkinRiseDrop, positive, or_true, and_true]

theorem heights_walk (t : MotzkinTree) : motzkinWalk 0 t.heights := by
  induction t with
  | leaf => trivial
  | unary t ih => exact ⟨Or.inl rfl, (walk_shift 0 _).mpr ih⟩
  | binary l r ihl ihr =>
    refine ⟨Or.inl rfl, ?_⟩
    rw [show l.heights.map Nat.succ ++ 0 :: r.heights =
        (l.heights.map Nat.succ ++ [0]) ++ r.heights by simp]
    exact motzkinWalk_append.mpr ⟨(rising_to_zero _).mpr ihl, by
      simpa only [motzkinEnd_snoc] using ihr⟩

private theorem first_zero (xs : List ℕ) :
    (∃ t : List ℕ, xs = t.map Nat.succ) ∨
      ∃ t : List ℕ, ∃ r, xs = t.map Nat.succ ++ 0 :: r := by
  induction xs with
  | nil => exact Or.inl ⟨[], rfl⟩
  | cons a xs ih =>
    cases a with
    | zero => exact Or.inr ⟨[], xs, rfl⟩
    | succ a =>
      rcases ih with ⟨t, rfl⟩ | ⟨t, r, rfl⟩
      · exact Or.inl ⟨a :: t, rfl⟩
      · exact Or.inr ⟨a :: t, r, rfl⟩

theorem heights_surjective (xs : List ℕ) (walk : motzkinWalk 0 xs) :
    ∃ t : MotzkinTree, t.heights = xs := by
  generalize e : xs.length = n
  induction n using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases xs with
    | nil => exact ⟨leaf, rfl⟩
    | cons a xs =>
      have ha : a = 1 := by
        have step := walk.1
        unfold motzkinRiseDrop at step
        omega
      subst a
      have hw : motzkinWalk 1 xs := walk.2
      rcases first_zero xs with ⟨u,rfl⟩ | ⟨u,v,rfl⟩
      · obtain ⟨t, rfl⟩ := ih u.length (by simp at e; omega) u ((walk_shift 0 u).mp hw) rfl
        exact ⟨unary t, rfl⟩
      · rw [show u.map Nat.succ ++ 0 :: v = (u.map Nat.succ ++ [0]) ++ v by simp] at hw
        obtain ⟨hleft, hright⟩ := motzkinWalk_append.mp hw
        obtain ⟨l, rfl⟩ := ih u.length (by simp at e; omega) u ((rising_to_zero u).mp hleft) rfl
        obtain ⟨r, rfl⟩ := ih v.length (by simp at e; omega) v (by simpa only [motzkinEnd_snoc] using hright) rfl
        exact ⟨binary l r, rfl⟩

private theorem take_positive (l r : List ℕ) :
    (l.map Nat.succ ++ 0 :: r).takeWhile (fun i => decide (0 < i)) = l.map Nat.succ := by
  rw [List.takeWhile_append_of_pos]
  · simp
  · simp +contextual

private theorem map_succ_inj {l r : List ℕ} (e : l.map Nat.succ = r.map Nat.succ) : l = r := by
  simpa [List.map_map, Function.comp_def] using congrArg (List.map Nat.pred) e

theorem heights_injective : Function.Injective heights := by
  intro s t
  induction s generalizing t with
  | leaf => cases t <;> simp [heights]
  | unary s ih =>
    cases t with
    | leaf => simp [heights]
    | unary t =>
      intro h
      exact congrArg unary (ih (map_succ_inj (List.cons.inj h).2))
    | binary l r =>
      intro h
      have z : 0 ∈ l.heights.map Nat.succ ++ 0 :: r.heights := by simp
      have hz := (List.cons.inj h).2 ▸ (show 0 ∉ s.heights.map Nat.succ by simp)
      exact (hz z).elim
  | binary l r ihl ihr =>
    cases t with
    | leaf => simp [heights]
    | unary t =>
      intro h
      have z : 0 ∈ l.heights.map Nat.succ ++ 0 :: r.heights := by simp
      have hz := (List.cons.inj h).2 ▸ z
      simp at hz
    | binary a b =>
      intro h
      have e := (List.cons.inj h).2
      have ep := congrArg (List.takeWhile (fun i : ℕ => decide (0 < i))) e
      rw [take_positive, take_positive] at ep
      obtain rfl : l = a := ihl (map_succ_inj ep)
      have eql := List.append_cancel_left e
      obtain rfl : r = b := ihr (List.cons.inj eql).2
      rfl

noncomputable def historyEquiv (n : ℕ) : {t : MotzkinTree // t.weight = n} ≃ MotzkinHistories n :=
  Equiv.ofBijective (fun t => ⟨t.val.heights, (heights_length _).trans t.prop, heights_walk _⟩)
    ⟨fun _ _ h => Subtype.ext (heights_injective (congrArg Subtype.val h)), by
      rintro ⟨l, hl, walk⟩
      obtain ⟨t, rfl⟩ := heights_surjective l walk
      exact ⟨⟨t, (heights_length t).symm.trans hl⟩, rfl⟩⟩

end MotzkinTree
