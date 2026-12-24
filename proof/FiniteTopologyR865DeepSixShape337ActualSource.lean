module

public import FiniteTopologyR865DeepSixOriginalThresholdGeometry
public import FiniteTopologyR865DeepSixShape337SourceAliasBank
public import FiniteTopologyR865DeepSixShape337TargetAliasBank
public import FiniteTopologyR490MiddleOrderedIndices
public import FiniteTopologyModernDeepSix13NoBeatSourceLevels

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.Shape337

open Topology ObstructionStructure WeakDeletionLevelLayouts R490FloorChecks
open MarkedOrder.DeepSix13NoBeat

/-- The exact ordered geometry used by the archived floor-four argument,
with its original fixed aliases restricted to the ordered source addresses. -/
def checkOrderedPrefix (i : Nat) : Bool :=
  prefixCheckFloorWithCoverGate 12 3 7 4
    (sourceAliases.map OriginalRelabel.raw) (targetAliases.map OriginalRelabel.raw)
    ((prefixes 3 3)[i]?.getD [])

/-- The ordered roster has 54 positions. Their validated disposition supplies
the shape-337 floor for every actual deep-six weak deletion. -/
theorem target_floor_of_ordered_checks
    (allChecked : ∀ i ∈ ordered336Addresses, checkOrderedPrefix i = true) :
    ShapeFloor 3 3 7 := by
  intro M _ _ b j size clean actual mins mids peaks
  obtain ⟨_, _, connected, ends⟩ := actual
  obtain ⟨weak, old, new⟩ := ends.holds
  refine floor_of_ordered_threshold_prefixes (q := 4) (by omega : 1 < Nat.card M.Point)
    (by decide : 3+3+7=12+1) ?_ sourceAliasBank targetAliasBank M.mark weak clean
    ((orderComponentCount_eq_one_iff_connected M.mark).mp connected) mins mids peaks old.1 new.1.1
  intro base listed ordered
  obtain ⟨i, address, found⟩ := covers_ordered336_prefix_address listed ordered
  simpa only [checkOrderedPrefix, found, Option.getD_some] using allChecked i address

#print axioms target_floor_of_ordered_checks

end FiniteTopology.R865DeepSixThreshold.Shape337
