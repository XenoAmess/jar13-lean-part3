module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes1_01Upper : List Rows := [[3, 59, 79, 103], [3, 59, 79, 107], [3, 59, 79, 111], [3, 59, 99], [3, 59, 103], [3, 59, 107], [3, 59, 111], [3, 63, 63, 71, 99], [3, 63, 63, 71, 103], [3, 63, 63, 71, 107], [3, 63, 63, 71, 111], [3, 63, 63, 75, 99], [3, 63, 63, 75, 103], [3, 63, 63, 75, 107], [3, 63, 63, 75, 111], [3, 63, 63, 79, 99], [3, 63, 63, 79, 103], [3, 63, 63, 79, 107], [3, 63, 63, 79, 111], [3, 63, 63, 99], [3, 63, 63, 103], [3, 63, 63, 107], [3, 63, 63, 111], [3, 63, 71, 99], [3, 63, 71, 103], [3, 63, 71, 107], [3, 63, 71, 111], [3, 63, 75, 99], [3, 63, 75, 103], [3, 63, 75, 107], [3, 63, 75, 111], [3, 63, 79, 99], [3, 63, 79, 103], [3, 63, 79, 107], [3, 63, 79, 111], [3, 63, 99], [3, 63, 103], [3, 63, 107], [3, 63, 111], [3, 99], [3, 103], [3, 107], [3, 111], [5, 5, 39], [5, 5, 43], [5, 5, 47], [5, 5, 59, 99], [5, 5, 59, 103], [5, 5, 59, 107], [5, 5, 59, 111], [5, 5, 63, 99], [5, 5, 63, 103], [5, 5, 63, 107], [5, 5, 63, 111], [5, 5, 99], [5, 5, 103], [5, 5, 107], [5, 5, 111], [5, 6, 39], [5, 6, 43], [5, 6, 47], [5, 6, 59, 99], [5, 6, 59, 103], [5, 6, 59, 107], [5, 6, 59, 111], [5, 6, 63, 99], [5, 6, 63, 103], [5, 6, 63, 107], [5, 6, 63, 111], [5, 6, 99], [5, 6, 103], [5, 6, 107], [5, 6, 111], [5, 7, 39], [5, 7, 43], [5, 7, 47], [5, 7, 59, 99], [5, 7, 59, 103], [5, 7, 59, 107], [5, 7, 59, 111], [5, 7, 63, 99], [5, 7, 63, 103], [5, 7, 63, 107], [5, 7, 63, 111], [5, 7, 99], [5, 7, 103], [5, 7, 107], [5, 7, 111], [5, 15, 39], [5, 15, 43], [5, 15, 47], [5, 15, 51, 99], [5, 15, 51, 103], [5, 15, 51, 107], [5, 15, 51, 111], [5, 15, 55, 99]]

def lowDim345Lower3333Prefixes1_01 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes1_01Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm1⟩)

private theorem lowDim345Lower3333Prefixes1_01Checked :
    lowDim345Lower3333Prefixes1_01Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm1) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes1_01Valid : ∀ witness ∈ lowDim345Lower3333Prefixes1_01, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm1_perm lowDim345Lower3333Perm1_layers
    lowDim345Lower3333Perm1_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes1_01Checked upper prior)

#print axioms lowDim345Lower3333Prefixes1_01Valid

end FiniteTopology.HighTarget
