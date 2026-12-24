module

public import FiniteTopologyR490MiddleOrderedFloor
public import FiniteTopologyR490MiddleOrderedIndices
public import FiniteTopologyR865OriginalNoBeat13LargeRawTargetFloor

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat

open Topology ObstructionStructure WeakDeletionLevelLayouts R490FloorChecks R490FloorChecks.CoverGate

def original337OrderedPrefixCheck (i : Nat) : Bool :=
  prefixCheckCovered 12 3 7 7 [] originalNoBeat13LargeTargetRows
    ((prefixes 3 3)[i]?.getD [])

def original427OrderedPrefixCheck (i : Nat) : Bool :=
  prefixCheckCovered 12 4 7 7 [] originalNoBeat13LargeTargetRows
    ((prefixes 4 2)[i]?.getD [])

private theorem original13NoBeat_empty_source_cover : FixedSmallCoverBank 6 [] := by
  intro n r order size found
  simp at found

theorem original337_floor_of_ordered_prefixes {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    (check : ∀ i ∈ ordered336Addresses, original337OrderedPrefixCheck i = true)
    (size : Nat.card P = 13) (free : NoBeat P) (mark : P) (weak : IsWeakPoint mark)
    (connected : ∀ y, (comparabilitySetoid P).r y mark)
    (before : HasOrdinaryCategory (WithLowerSet P) 7)
    (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ mark}) 2)
    (shape : (minima P).card = 3 ∧ (middle P).card = 3 ∧ (maxima P).card = 7) : 4 ≤ (2 : Nat) := by
  apply floor_of_ordered_middle_prefix_checks (by decide : 0 < 7) (by omega) (by decide : 3+3+7 = 12+1)
    _ original13NoBeat_empty_source_cover original_noBeat13LargeTargetFloor
    mark weak free connected shape.1 shape.2.1 shape.2.2 before after
  intro base listed ordered
  obtain ⟨i, address, eq⟩ := covers_ordered336_prefix_address listed ordered
  simpa only [original337OrderedPrefixCheck, eq, Option.getD_some] using check i address

theorem original427_floor_of_ordered_prefixes {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    (check : ∀ i ∈ ordered426Addresses, original427OrderedPrefixCheck i = true)
    (size : Nat.card P = 13) (free : NoBeat P) (mark : P) (weak : IsWeakPoint mark)
    (connected : ∀ y, (comparabilitySetoid P).r y mark)
    (before : HasOrdinaryCategory (WithLowerSet P) 7)
    (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ mark}) 2)
    (shape : (minima P).card = 4 ∧ (middle P).card = 2 ∧ (maxima P).card = 7) : 4 ≤ (2 : Nat) := by
  apply floor_of_ordered_middle_prefix_checks (by decide : 0 < 7) (by omega) (by decide : 4+2+7 = 12+1)
    _ original13NoBeat_empty_source_cover original_noBeat13LargeTargetFloor
    mark weak free connected shape.1 shape.2.1 shape.2.2 before after
  intro base listed ordered
  obtain ⟨i, address, eq⟩ := covers_ordered426_prefix_address listed ordered
  simpa only [original427OrderedPrefixCheck, eq, Option.getD_some] using check i address

#print axioms original337_floor_of_ordered_prefixes
#print axioms original427_floor_of_ordered_prefixes

end FiniteTopology.WeakDeletionAddSixNoBeat
