module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes0_00
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes0_01
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes0_02
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes1_00
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes1_01
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes1_02
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes1_03
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes1_04
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes1_05
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes1_06
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes1_07
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes1_08
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes1_09
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes2_00
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes2_01
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes2_02
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes2_03
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes2_04
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes2_05
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes2_06
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes2_07
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes2_08
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes2_09
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes2_10
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes2_11
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes2_12
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes2_13
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes2_14
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes2_15
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes2_16
public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixes3_00

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333PrefixGroups : List (List RankPrefixWitness) := [
  lowDim345Lower3333Prefixes0_00,
  lowDim345Lower3333Prefixes0_01,
  lowDim345Lower3333Prefixes0_02,
  lowDim345Lower3333Prefixes1_00,
  lowDim345Lower3333Prefixes1_01,
  lowDim345Lower3333Prefixes1_02,
  lowDim345Lower3333Prefixes1_03,
  lowDim345Lower3333Prefixes1_04,
  lowDim345Lower3333Prefixes1_05,
  lowDim345Lower3333Prefixes1_06,
  lowDim345Lower3333Prefixes1_07,
  lowDim345Lower3333Prefixes1_08,
  lowDim345Lower3333Prefixes1_09,
  lowDim345Lower3333Prefixes2_00,
  lowDim345Lower3333Prefixes2_01,
  lowDim345Lower3333Prefixes2_02,
  lowDim345Lower3333Prefixes2_03,
  lowDim345Lower3333Prefixes2_04,
  lowDim345Lower3333Prefixes2_05,
  lowDim345Lower3333Prefixes2_06,
  lowDim345Lower3333Prefixes2_07,
  lowDim345Lower3333Prefixes2_08,
  lowDim345Lower3333Prefixes2_09,
  lowDim345Lower3333Prefixes2_10,
  lowDim345Lower3333Prefixes2_11,
  lowDim345Lower3333Prefixes2_12,
  lowDim345Lower3333Prefixes2_13,
  lowDim345Lower3333Prefixes2_14,
  lowDim345Lower3333Prefixes2_15,
  lowDim345Lower3333Prefixes2_16,
  lowDim345Lower3333Prefixes3_00
]

def lowDim345Lower3333PruningWitnesses : List RankPrefixWitness :=
  lowDim345Lower3333PrefixGroups.flatten
theorem lowDim345Lower3333PruningWitnessesValid :
    ∀ witness ∈ lowDim345Lower3333PruningWitnesses, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨group,inGroups,listed⟩ := List.mem_flatten.mp present
  simp only [lowDim345Lower3333PrefixGroups,List.mem_cons,List.not_mem_nil,or_false] at inGroups
  rcases inGroups with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lowDim345Lower3333Prefixes0_00Valid witness listed
  · exact lowDim345Lower3333Prefixes0_01Valid witness listed
  · exact lowDim345Lower3333Prefixes0_02Valid witness listed
  · exact lowDim345Lower3333Prefixes1_00Valid witness listed
  · exact lowDim345Lower3333Prefixes1_01Valid witness listed
  · exact lowDim345Lower3333Prefixes1_02Valid witness listed
  · exact lowDim345Lower3333Prefixes1_03Valid witness listed
  · exact lowDim345Lower3333Prefixes1_04Valid witness listed
  · exact lowDim345Lower3333Prefixes1_05Valid witness listed
  · exact lowDim345Lower3333Prefixes1_06Valid witness listed
  · exact lowDim345Lower3333Prefixes1_07Valid witness listed
  · exact lowDim345Lower3333Prefixes1_08Valid witness listed
  · exact lowDim345Lower3333Prefixes1_09Valid witness listed
  · exact lowDim345Lower3333Prefixes2_00Valid witness listed
  · exact lowDim345Lower3333Prefixes2_01Valid witness listed
  · exact lowDim345Lower3333Prefixes2_02Valid witness listed
  · exact lowDim345Lower3333Prefixes2_03Valid witness listed
  · exact lowDim345Lower3333Prefixes2_04Valid witness listed
  · exact lowDim345Lower3333Prefixes2_05Valid witness listed
  · exact lowDim345Lower3333Prefixes2_06Valid witness listed
  · exact lowDim345Lower3333Prefixes2_07Valid witness listed
  · exact lowDim345Lower3333Prefixes2_08Valid witness listed
  · exact lowDim345Lower3333Prefixes2_09Valid witness listed
  · exact lowDim345Lower3333Prefixes2_10Valid witness listed
  · exact lowDim345Lower3333Prefixes2_11Valid witness listed
  · exact lowDim345Lower3333Prefixes2_12Valid witness listed
  · exact lowDim345Lower3333Prefixes2_13Valid witness listed
  · exact lowDim345Lower3333Prefixes2_14Valid witness listed
  · exact lowDim345Lower3333Prefixes2_15Valid witness listed
  · exact lowDim345Lower3333Prefixes2_16Valid witness listed
  · exact lowDim345Lower3333Prefixes3_00Valid witness listed

#print axioms lowDim345Lower3333PruningWitnessesValid

end FiniteTopology.HighTarget
