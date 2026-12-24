module

public import FiniteTopologyLSWeakDeletionDoubleSupportMixedSlices
public import FiniteTopologyLSWeakDeletionHighTargetLowDimensionalPairGraph

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

/-- Three fixed upper columns, with the other two supplied by the candidate. -/
structure R865345Triangle (lower : Rows) where
  middle : Rows
  firstFree : Nat
  secondFree : Nat
  certified : ∀ a b : Nat, a < 128 → b < 128 →
    lowDimensionalPairPartitionCheck 2 12
      (transposeRows (lower ++ (middle.set firstFree a).set secondFree b)) = true

variable {lower : Rows}

def R865345Triangle.checks (rule : R865345Triangle lower) (upper : Rows) : Bool :=
  let a := upper[rule.firstFree]?.getD 128
  let b := upper[rule.secondFree]?.getD 128
  (decide (a < 128) && decide (b < 128)) &&
    (upper == (rule.middle.set rule.firstFree a).set rule.secondFree b)

theorem R865345Triangle.sound {rule : R865345Triangle lower} {upper : Rows}
    (checked : rule.checks upper = true) :
    lowDimensionalPairPartitionCheck 2 12
      (transposeRows (lower ++ upper)) = true := by
  simp only [R865345Triangle.checks, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at checked
  obtain ⟨⟨aBound, bBound⟩, fills⟩ := checked
  exact (congrArg (fun final => lowDimensionalPairPartitionCheck 2 12
    (transposeRows (lower ++ final))) fills).trans
      (rule.certified _ _ aBound bBound)

def r865345TriangleAt (rules : Array (Array (R865345Triangle lower))) (i : Nat)
    (upper : Rows) : Bool :=
  match (rules[i / 64]?).bind (fun group => group[i % 64]?) with
  | some rule => rule.checks upper
  | none => false

theorem r865345TriangleAt_sound {rules : Array (Array (R865345Triangle lower))}
    {i : Nat} {upper : Rows} (checked : r865345TriangleAt rules i upper = true) :
    lowDimensionalPairPartitionCheck 2 12
      (transposeRows (lower ++ upper)) = true := by
  unfold r865345TriangleAt at checked
  split at checked
  · exact R865345Triangle.sound checked
  · contradiction

def r865345TriangleKey (coordinates : Nat × Nat × Nat) (upper : Rows) : Nat :=
  let (i,j,k) := coordinates
  packUpperKey [i,j,k,upper[i]?.getD 128,upper[j]?.getD 128,upper[k]?.getD 128]

def r865345TriangleLookup (rules : Array (Array (R865345Triangle lower)))
    (index : PackedRelabelIndex) (coordinates : List (Nat × Nat × Nat)) (upper : Rows) : Bool :=
  coordinates.any fun projection =>
    match index.find? (r865345TriangleKey projection upper) with
    | some hint => r865345TriangleAt rules hint.representative upper
    | none => false

theorem r865345TriangleLookup_sound {rules : Array (Array (R865345Triangle lower))}
    {index : PackedRelabelIndex} {coordinates : List (Nat × Nat × Nat)} {upper : Rows}
    (checked : r865345TriangleLookup rules index coordinates upper = true) :
    lowDimensionalPairPartitionCheck 2 12
      (transposeRows (lower ++ upper)) = true := by
  obtain ⟨_, _, selected⟩ := List.any_eq_true.mp checked
  split at selected
  · exact r865345TriangleAt_sound selected
  · contradiction

def r865345CachedLeaf (lower : Rows) (supports : Rows → Bool) (bank : RelabelBank) (prep : RelabelLower)
    (upper : Rows) : Bool :=
  let above := transposeRows (lower ++ upper)
  !(twiceCovered 7 (upper.foldl addCoverage (0,0))) ||
    (supports upper || (!(noPrincipalUpper 12 above) || matchPrepared 12 bank prep upper above))

theorem r865345CachedLeaf_sound {supports : Rows → Bool}
    (sound : ∀ upper, supports upper = true →
      lowDimensionalPairPartitionCheck 2 12 (transposeRows (lower ++ upper)) = true)
    {bank : RelabelBank} {prep : RelabelLower} {upper : Rows}
    (checked : r865345CachedLeaf lower supports bank prep upper = true) :
    doubleSupportMixedLeaf 7 12 (lowDimensionalPairPartitionCheck 2 12)
      bank prep lower upper = true := by
  simp only [r865345CachedLeaf, Bool.or_eq_true_iff] at checked
  rcases checked with sparse | accepted | principal | matched
  · simp [doubleSupportMixedLeaf, sparse]
  · simp [doubleSupportMixedLeaf, sound upper accepted]
  · simp [doubleSupportMixedLeaf, principal]
  · simp [doubleSupportMixedLeaf, matched]

#print axioms R865345Triangle.sound
#print axioms r865345TriangleAt_sound
#print axioms r865345TriangleLookup_sound
#print axioms r865345CachedLeaf_sound

end FiniteTopology.HighTarget
