module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes0_02Upper : List Rows := [[31, 31, 83], [31, 31, 87], [31, 31, 91], [31, 31, 95], [31, 71], [31, 75], [31, 79], [31, 83], [31, 87], [31, 91], [31, 95], [71], [75], [79], [83], [87], [91], [95]]

def lowDim345Lower3333Prefixes0_02 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes0_02Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm0⟩)

private theorem lowDim345Lower3333Prefixes0_02Checked :
    lowDim345Lower3333Prefixes0_02Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm0) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes0_02Valid : ∀ witness ∈ lowDim345Lower3333Prefixes0_02, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm0_perm lowDim345Lower3333Perm0_layers
    lowDim345Lower3333Perm0_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes0_02Checked upper prior)

#print axioms lowDim345Lower3333Prefixes0_02Valid

end FiniteTopology.HighTarget
