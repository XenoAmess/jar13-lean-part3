module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes1_00Upper : List Rows := [[3, 3, 39], [3, 3, 43], [3, 3, 47], [3, 3, 59, 103], [3, 3, 59, 111], [3, 3, 63, 99], [3, 3, 63, 103], [3, 3, 63, 107], [3, 3, 63, 111], [3, 3, 99], [3, 3, 103], [3, 3, 107], [3, 3, 111], [3, 5, 39], [3, 5, 43], [3, 5, 47], [3, 5, 59, 99], [3, 5, 59, 103], [3, 5, 59, 107], [3, 5, 59, 111], [3, 5, 63, 99], [3, 5, 63, 103], [3, 5, 63, 107], [3, 5, 63, 111], [3, 5, 99], [3, 5, 103], [3, 5, 107], [3, 5, 111], [3, 7, 39], [3, 7, 43], [3, 7, 47], [3, 7, 59, 99], [3, 7, 59, 103], [3, 7, 59, 107], [3, 7, 59, 111], [3, 7, 63, 99], [3, 7, 63, 103], [3, 7, 63, 107], [3, 7, 63, 111], [3, 7, 99], [3, 7, 103], [3, 7, 107], [3, 7, 111], [3, 15, 39], [3, 15, 43], [3, 15, 47], [3, 15, 51, 99], [3, 15, 51, 103], [3, 15, 51, 107], [3, 15, 51, 111], [3, 15, 55, 99], [3, 15, 55, 103], [3, 15, 55, 107], [3, 15, 55, 111], [3, 15, 59, 99], [3, 15, 59, 103], [3, 15, 59, 107], [3, 15, 59, 111], [3, 15, 63, 99], [3, 15, 63, 103], [3, 15, 63, 107], [3, 15, 63, 111], [3, 15, 99], [3, 15, 103], [3, 15, 107], [3, 15, 111], [3, 39], [3, 43], [3, 47], [3, 59, 59, 71, 103], [3, 59, 59, 71, 111], [3, 59, 59, 79, 103], [3, 59, 59, 79, 111], [3, 59, 59, 103], [3, 59, 59, 111], [3, 59, 63, 71, 99], [3, 59, 63, 71, 103], [3, 59, 63, 71, 107], [3, 59, 63, 71, 111], [3, 59, 63, 75, 103], [3, 59, 63, 75, 111], [3, 59, 63, 79, 99], [3, 59, 63, 79, 103], [3, 59, 63, 79, 107], [3, 59, 63, 79, 111], [3, 59, 63, 99], [3, 59, 63, 103], [3, 59, 63, 107], [3, 59, 63, 111], [3, 59, 71, 99], [3, 59, 71, 103], [3, 59, 71, 107], [3, 59, 71, 111], [3, 59, 75, 103], [3, 59, 75, 111], [3, 59, 79, 99]]

def lowDim345Lower3333Prefixes1_00 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes1_00Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm1⟩)

private theorem lowDim345Lower3333Prefixes1_00Checked :
    lowDim345Lower3333Prefixes1_00Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm1) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes1_00Valid : ∀ witness ∈ lowDim345Lower3333Prefixes1_00, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm1_perm lowDim345Lower3333Perm1_layers
    lowDim345Lower3333Perm1_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes1_00Checked upper prior)

#print axioms lowDim345Lower3333Prefixes1_00Valid

end FiniteTopology.HighTarget
