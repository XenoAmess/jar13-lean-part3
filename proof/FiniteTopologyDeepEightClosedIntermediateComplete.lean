module

public import FiniteTopologyDeepEightClosedIntermediate00
public import FiniteTopologyDeepEightClosedIntermediate01
public import FiniteTopologyDeepEightClosedIntermediate02
public import FiniteTopologyDeepEightClosedIntermediate03
public import FiniteTopologyDeepEightClosedIntermediate04
public import FiniteTopologyDeepEightClosedIntermediate05
public import FiniteTopologyDeepEightClosedIntermediate06
public import FiniteTopologyDeepEightClosedIntermediate07

@[expose] public section

namespace FiniteTopology.DeepEightScreen

set_option maxRecDepth 11000
set_option maxHeartbeats 0

def testedClosedIntermediates : List { w : List ClosedIntermediateWitness // w.all ClosedIntermediateWitness.check = true } := [
  ⟨ClosedMiddle00.rows, ClosedMiddle00.checked⟩,
  ⟨ClosedMiddle01.rows, ClosedMiddle01.checked⟩,
  ⟨ClosedMiddle02.rows, ClosedMiddle02.checked⟩,
  ⟨ClosedMiddle03.rows, ClosedMiddle03.checked⟩,
  ⟨ClosedMiddle04.rows, ClosedMiddle04.checked⟩,
  ⟨ClosedMiddle05.rows, ClosedMiddle05.checked⟩,
  ⟨ClosedMiddle06.rows, ClosedMiddle06.checked⟩,
  ⟨ClosedMiddle07.rows, ClosedMiddle07.checked⟩
]

def closedIntermediateRows : List Rows :=
  testedClosedIntermediates.flatMap (fun batch => batch.val.map ClosedIntermediateWitness.base)

theorem closedIntermediateRows_count : closedIntermediateRows.length = 509 := by decide +kernel

theorem listed_closed_intermediate_excludes {r : Rows} (listed : r ∈ closedIntermediateRows)
    {d : DownUpDescriptor} (allowed : d ∈ beatInsertionDescriptorsAt 12 r 11)
    (order : StrictOrder 13 (appendDownUp 12 r d)) :
    ¬ MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows order 11) 8 2 8 1 := by
  obtain ⟨batch, _, rowListed⟩ := List.mem_flatMap.mp listed
  obtain ⟨claim, located, rfl⟩ := List.mem_map.mp rowListed
  exact claim.excludes (List.all_eq_true.mp batch.property claim located) allowed order

#print axioms closedIntermediateRows_count
#print axioms listed_closed_intermediate_excludes

end FiniteTopology.DeepEightScreen
