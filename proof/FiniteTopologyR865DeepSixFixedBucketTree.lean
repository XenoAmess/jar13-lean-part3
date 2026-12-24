module

public import FiniteTopologyR865DeepSixOriginalIndexedThreshold

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold

open R490FloorChecks.Light

/-- An index into the already certified list of target buckets. Each fork carries
the number of bucket positions in its left child. The recursion visits one child. -/
inductive FixedBucketTree where
  | leaf (rows : List Rows)
  | fork (leftLength : Nat) (left right : FixedBucketTree)

namespace FixedBucketTree

def flatten : FixedBucketTree → List (List Rows)
  | .leaf rows => [rows]
  | .fork _ left right => left.flatten ++ right.flatten

def size : FixedBucketTree → Nat
  | .leaf _ => 1
  | .fork _ left right => left.size + right.size

def wellFormed : FixedBucketTree → Bool
  | .leaf _ => true
  | .fork leftLength left right => ((leftLength == left.size) && left.wellFormed) && right.wellFormed

def get (tree : FixedBucketTree) (index : Nat) : List Rows :=
  match tree with
  | .leaf rows => if index = 0 then rows else []
  | .fork leftLength left right =>
      if index < leftLength then left.get index else right.get (index - leftLength)

theorem flatten_length (tree : FixedBucketTree) : tree.flatten.length = tree.size := by
  induction tree with
  | leaf => rfl
  | fork len left right leftIH rightIH => simp [flatten, size, leftIH, rightIH]

theorem get_eq_flatten (tree : FixedBucketTree) (valid : tree.wellFormed = true) (index : Nat) :
    tree.get index = tree.flatten[index]?.getD [] := by
  induction tree generalizing index with
  | leaf rows => cases index <;> rfl
  | fork len left right leftIH rightIH =>
    have data : (len = left.size ∧ left.wellFormed = true) ∧ right.wellFormed = true := by
      simpa only [wellFormed, Bool.and_eq_true, beq_iff_eq] using valid
    have length : len = left.flatten.length := data.1.1.trans left.flatten_length.symm
    by_cases inLeft : index < len
    · have bounded : index < left.flatten.length := length ▸ inLeft
      rw [get, if_pos inLeft, flatten, List.getElem?_append_left bounded]
      exact leftIH data.1.2 index
    · have bounded : left.flatten.length ≤ index := length ▸ Nat.le_of_not_gt inLeft
      rw [get, if_neg inLeft, flatten, List.getElem?_append_right bounded, ← length]
      exact rightIH data.2 (index-len)

def contains (tree : FixedBucketTree) (r : Rows) : Bool :=
  (tree.get (RowBank.address tree.size r)).contains r

theorem contains_eq_rowBank (tree : FixedBucketTree) {bank : RowBank}
    (valid : tree.wellFormed = true) (same : tree.flatten = bank.buckets.toList) :
    tree.contains = bank.contains := by
  funext row
  have count : tree.size = bank.buckets.size := by
    rw [← tree.flatten_length, same, Array.length_toList]
  simp only [contains, RowBank.contains, count, tree.get_eq_flatten valid, same, Array.getElem?_toList]

#print axioms get_eq_flatten
#print axioms contains_eq_rowBank

end FixedBucketTree
end FiniteTopology.R865DeepSixThreshold
