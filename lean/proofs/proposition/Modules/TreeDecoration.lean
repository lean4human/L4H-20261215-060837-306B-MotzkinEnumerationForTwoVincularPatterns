import WalkTrees

namespace MotzkinTree

/-- Forget the unary vertices. -/
def skeleton : MotzkinTree → BinaryTree Unit
  | leaf => .nil
  | unary t => t.skeleton
  | binary l r => .node () l.skeleton r.skeleton

/-- The unary chain lengths in preorder, including the chains above leaves. -/
def chainLengths : MotzkinTree → List ℕ
  | leaf => [0]
  | unary t => (t.chainLengths.headD 0 + 1) :: t.chainLengths.tail
  | binary l r => 0 :: (l.chainLengths ++ r.chainLengths)

theorem chainLengths_length (t : MotzkinTree) :
    t.chainLengths.length = 2 * t.skeleton.numNodes + 1 := by
  induction t with
  | leaf => rfl
  | unary t ih =>
    simp only [chainLengths, skeleton, List.length_cons, List.length_tail]
    omega
  | binary l r ihl ihr =>
    simp only [chainLengths, skeleton, List.length_cons, List.length_append, BinaryTree.numNodes]
    omega

theorem weight_eq (t : MotzkinTree) : t.weight = 2 * t.skeleton.numNodes + t.chainLengths.sum := by
  induction t with
  | leaf => rfl
  | unary t ih =>
    have h := chainLengths_length t
    cases e : t.chainLengths with
    | nil => simp [e] at h
    | cons a l =>
      simp only [weight, skeleton, chainLengths, e, List.headD_cons, List.tail_cons, List.sum_cons] at *
      omega
  | binary l r ihl ihr =>
    simp only [weight, skeleton, chainLengths, List.sum_cons, List.sum_append, BinaryTree.numNodes]
    omega

def addChain : ℕ → MotzkinTree → MotzkinTree
  | 0, t => t
  | q+1, t => unary (addChain q t)

@[simp] theorem skeleton_addChain (q : ℕ) (t : MotzkinTree) :
    (addChain q t).skeleton = t.skeleton := by
  induction q with
  | zero => rfl
  | succ q ih => exact ih

theorem chainLengths_addChain (q : ℕ) (t : MotzkinTree) (a : ℕ) (l : List ℕ)
    (h : t.chainLengths = a :: l) :
    (addChain q t).chainLengths = (a+q) :: l := by
  induction q with
  | zero => exact h
  | succ q ih => simp only [addChain, chainLengths, ih, List.headD_cons, List.tail_cons, Nat.add_assoc]

/-- Restore the unary chains at the root and at the vertices of each subtree. -/
def decorate : BinaryTree Unit → List ℕ → MotzkinTree
  | .nil, q => addChain (q.headD 0) leaf
  | .node _ l r, q =>
    addChain (q.headD 0)
      (binary (decorate l (q.tail.take (2*l.numNodes+1))) (decorate r (q.tail.drop (2*l.numNodes+1))))

@[simp] theorem skeleton_decorate (t : BinaryTree Unit) (l : List ℕ) :
    (decorate t l).skeleton = t := by
  induction t generalizing l with
  | nil => simp [decorate, skeleton]
  | node u t s ht hs => cases u; simp [decorate, skeleton, ht, hs]

theorem chainLengths_decorate (t : BinaryTree Unit) (l : List ℕ)
    (hlen : l.length = 2*t.numNodes+1) : (decorate t l).chainLengths = l := by
  induction t generalizing l with
  | nil =>
    cases l with
    | nil => simp at hlen
    | cons a l =>
      have hl : l = [] := by simpa using hlen
      subst l
      simpa only [decorate, List.headD_cons, Nat.zero_add] using chainLengths_addChain a leaf 0 [] rfl
  | node u t s ht hs =>
    cases l with
    | nil => simp at hlen
    | cons a l =>
      simp only [List.length_cons, BinaryTree.numNodes] at hlen
      have htlen : (l.take (2*t.numNodes+1)).length = 2*t.numNodes+1 := by
        rw [List.length_take, Nat.min_eq_left (by omega)]
      have hslen : (l.drop (2*t.numNodes+1)).length = 2*s.numNodes+1 := by
        rw [List.length_drop]
        omega
      simp only [decorate, List.headD_cons, List.tail_cons]
      rw [chainLengths_addChain a _ 0 (l.take (2*t.numNodes+1) ++ l.drop (2*t.numNodes+1))]
      · simp
      · simp only [chainLengths, ht _ htlen, hs _ hslen]

theorem decorate_skeleton (t : MotzkinTree) : decorate t.skeleton t.chainLengths = t := by
  induction t with
  | leaf => rfl
  | unary t ih =>
    cases h : t.chainLengths with
    | nil => have hl := chainLengths_length t; simp [h] at hl
    | cons a l =>
      have e : decorate t.skeleton ((a+1) :: l) = unary (decorate t.skeleton (a :: l)) := by
        cases t.skeleton <;> rfl
      rw [skeleton, chainLengths, h, List.headD_cons, List.tail_cons, e]
      exact congrArg unary (h ▸ ih)
  | binary l r ihl ihr =>
    simp only [skeleton, chainLengths, decorate, List.headD_cons, List.tail_cons, addChain]
    rw [← chainLengths_length l]
    simp [ihl, ihr]

end MotzkinTree
