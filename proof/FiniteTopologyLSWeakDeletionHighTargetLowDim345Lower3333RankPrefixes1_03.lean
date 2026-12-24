module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes1_03Upper : List Rows := [[5, 99], [5, 103], [5, 107], [5, 111], [7, 7, 39], [7, 7, 43], [7, 7, 47], [7, 7, 59, 99], [7, 7, 59, 103], [7, 7, 59, 107], [7, 7, 59, 111], [7, 7, 63, 99], [7, 7, 63, 103], [7, 7, 63, 107], [7, 7, 63, 111], [7, 7, 99], [7, 7, 103], [7, 7, 107], [7, 7, 111], [7, 15, 39], [7, 15, 43], [7, 15, 47], [7, 15, 51, 99], [7, 15, 51, 103], [7, 15, 51, 107], [7, 15, 51, 111], [7, 15, 55, 99], [7, 15, 55, 103], [7, 15, 55, 107], [7, 15, 55, 111], [7, 15, 59, 99], [7, 15, 59, 103], [7, 15, 59, 107], [7, 15, 59, 111], [7, 15, 63, 99], [7, 15, 63, 103], [7, 15, 63, 107], [7, 15, 63, 111], [7, 15, 99], [7, 15, 103], [7, 15, 107], [7, 15, 111], [7, 39], [7, 43], [7, 47], [7, 59, 59, 71, 99], [7, 59, 59, 71, 103], [7, 59, 59, 71, 107], [7, 59, 59, 71, 111], [7, 59, 59, 75, 103], [7, 59, 59, 75, 111], [7, 59, 59, 79, 99], [7, 59, 59, 79, 103], [7, 59, 59, 79, 107], [7, 59, 59, 79, 111], [7, 59, 59, 99], [7, 59, 59, 103], [7, 59, 59, 107], [7, 59, 59, 111], [7, 59, 63, 71, 99], [7, 59, 63, 71, 103], [7, 59, 63, 71, 107], [7, 59, 63, 71, 111], [7, 59, 63, 75, 99], [7, 59, 63, 75, 103], [7, 59, 63, 75, 107], [7, 59, 63, 75, 111], [7, 59, 63, 79, 99], [7, 59, 63, 79, 103], [7, 59, 63, 79, 107], [7, 59, 63, 79, 111], [7, 59, 63, 99], [7, 59, 63, 103], [7, 59, 63, 107], [7, 59, 63, 111], [7, 59, 71, 99], [7, 59, 71, 103], [7, 59, 71, 107], [7, 59, 71, 111], [7, 59, 75, 99], [7, 59, 75, 103], [7, 59, 75, 107], [7, 59, 75, 111], [7, 59, 79, 99], [7, 59, 79, 103], [7, 59, 79, 107], [7, 59, 79, 111], [7, 59, 99], [7, 59, 103], [7, 59, 107], [7, 59, 111], [7, 63, 63, 71, 99], [7, 63, 63, 71, 103], [7, 63, 63, 71, 107], [7, 63, 63, 71, 111], [7, 63, 63, 75, 99]]

def lowDim345Lower3333Prefixes1_03 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes1_03Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm1⟩)

private theorem lowDim345Lower3333Prefixes1_03Checked :
    lowDim345Lower3333Prefixes1_03Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm1) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes1_03Valid : ∀ witness ∈ lowDim345Lower3333Prefixes1_03, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm1_perm lowDim345Lower3333Perm1_layers
    lowDim345Lower3333Perm1_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes1_03Checked upper prior)

#print axioms lowDim345Lower3333Prefixes1_03Valid

end FiniteTopology.HighTarget
