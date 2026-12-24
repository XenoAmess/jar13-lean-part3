module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes1_05Upper : List Rows := [[15, 51, 59, 111], [15, 51, 63, 71, 99], [15, 51, 63, 71, 103], [15, 51, 63, 71, 107], [15, 51, 63, 71, 111], [15, 51, 63, 75, 99], [15, 51, 63, 75, 103], [15, 51, 63, 75, 107], [15, 51, 63, 75, 111], [15, 51, 63, 79, 99], [15, 51, 63, 79, 103], [15, 51, 63, 79, 107], [15, 51, 63, 79, 111], [15, 51, 63, 99], [15, 51, 63, 103], [15, 51, 63, 107], [15, 51, 63, 111], [15, 51, 71, 99], [15, 51, 71, 103], [15, 51, 71, 107], [15, 51, 71, 111], [15, 51, 75, 99], [15, 51, 75, 103], [15, 51, 75, 107], [15, 51, 75, 111], [15, 51, 79, 99], [15, 51, 79, 103], [15, 51, 79, 107], [15, 51, 79, 111], [15, 51, 99], [15, 51, 103], [15, 51, 107], [15, 51, 111], [15, 55, 55, 71, 107], [15, 55, 55, 71, 111], [15, 55, 55, 75, 99], [15, 55, 55, 75, 103], [15, 55, 55, 75, 107], [15, 55, 55, 75, 111], [15, 55, 55, 79, 99], [15, 55, 55, 79, 103], [15, 55, 55, 79, 107], [15, 55, 55, 79, 111], [15, 55, 55, 99], [15, 55, 55, 103], [15, 55, 55, 107], [15, 55, 55, 111], [15, 55, 59, 71, 99], [15, 55, 59, 71, 103], [15, 55, 59, 71, 107], [15, 55, 59, 71, 111], [15, 55, 59, 75, 99], [15, 55, 59, 75, 103], [15, 55, 59, 75, 107], [15, 55, 59, 75, 111], [15, 55, 59, 79, 99], [15, 55, 59, 79, 103], [15, 55, 59, 79, 107], [15, 55, 59, 79, 111], [15, 55, 59, 99], [15, 55, 59, 103], [15, 55, 59, 107], [15, 55, 59, 111], [15, 55, 63, 71, 99], [15, 55, 63, 71, 103], [15, 55, 63, 71, 107], [15, 55, 63, 71, 111], [15, 55, 63, 75, 99], [15, 55, 63, 75, 103], [15, 55, 63, 75, 107], [15, 55, 63, 75, 111], [15, 55, 63, 79, 99], [15, 55, 63, 79, 103], [15, 55, 63, 79, 107], [15, 55, 63, 79, 111], [15, 55, 63, 99], [15, 55, 63, 103], [15, 55, 63, 107], [15, 55, 63, 111], [15, 55, 71, 99], [15, 55, 71, 103], [15, 55, 71, 107], [15, 55, 71, 111], [15, 55, 75, 99], [15, 55, 75, 103], [15, 55, 75, 107], [15, 55, 75, 111], [15, 55, 79, 99], [15, 55, 79, 103], [15, 55, 79, 107], [15, 55, 79, 111], [15, 55, 99], [15, 55, 103], [15, 55, 107], [15, 55, 111], [15, 59, 59, 71, 99]]

def lowDim345Lower3333Prefixes1_05 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes1_05Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm1⟩)

private theorem lowDim345Lower3333Prefixes1_05Checked :
    lowDim345Lower3333Prefixes1_05Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm1) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes1_05Valid : ∀ witness ∈ lowDim345Lower3333Prefixes1_05, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm1_perm lowDim345Lower3333Perm1_layers
    lowDim345Lower3333Perm1_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes1_05Checked upper prior)

#print axioms lowDim345Lower3333Prefixes1_05Valid

end FiniteTopology.HighTarget
