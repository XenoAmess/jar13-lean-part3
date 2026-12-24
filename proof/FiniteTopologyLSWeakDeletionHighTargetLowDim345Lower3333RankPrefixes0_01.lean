module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes0_01Upper : List Rows := [[5, 91], [5, 95], [7, 7, 71], [7, 7, 75], [7, 7, 79], [7, 7, 83], [7, 7, 87], [7, 7, 91], [7, 7, 95], [7, 15, 71], [7, 15, 75], [7, 15, 79], [7, 15, 83], [7, 15, 87], [7, 15, 91], [7, 15, 95], [7, 27, 71], [7, 27, 75], [7, 27, 79], [7, 27, 83], [7, 27, 87], [7, 27, 91], [7, 27, 95], [7, 31, 71], [7, 31, 75], [7, 31, 79], [7, 31, 83], [7, 31, 87], [7, 31, 91], [7, 31, 95], [7, 71], [7, 75], [7, 79], [7, 83], [7, 87], [7, 91], [7, 95], [15, 15, 71], [15, 15, 75], [15, 15, 79], [15, 15, 83], [15, 15, 87], [15, 15, 91], [15, 15, 95], [15, 23, 71], [15, 23, 75], [15, 23, 79], [15, 23, 83], [15, 23, 87], [15, 23, 91], [15, 23, 95], [15, 27, 71], [15, 27, 75], [15, 27, 79], [15, 27, 83], [15, 27, 87], [15, 27, 91], [15, 27, 95], [15, 31, 71], [15, 31, 75], [15, 31, 79], [15, 31, 83], [15, 31, 87], [15, 31, 91], [15, 31, 95], [15, 71], [15, 75], [15, 79], [15, 83], [15, 87], [15, 91], [15, 95], [27, 27, 71], [27, 27, 75], [27, 27, 79], [27, 27, 83], [27, 27, 87], [27, 27, 91], [27, 27, 95], [27, 31, 71], [27, 31, 75], [27, 31, 79], [27, 31, 83], [27, 31, 87], [27, 31, 91], [27, 31, 95], [27, 71], [27, 75], [27, 79], [27, 83], [27, 87], [27, 91], [27, 95], [31, 31, 71], [31, 31, 75], [31, 31, 79]]

def lowDim345Lower3333Prefixes0_01 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes0_01Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm0⟩)

private theorem lowDim345Lower3333Prefixes0_01Checked :
    lowDim345Lower3333Prefixes0_01Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm0) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes0_01Valid : ∀ witness ∈ lowDim345Lower3333Prefixes0_01, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm0_perm lowDim345Lower3333Perm0_layers
    lowDim345Lower3333Perm0_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes0_01Checked upper prior)

#print axioms lowDim345Lower3333Prefixes0_01Valid

end FiniteTopology.HighTarget
