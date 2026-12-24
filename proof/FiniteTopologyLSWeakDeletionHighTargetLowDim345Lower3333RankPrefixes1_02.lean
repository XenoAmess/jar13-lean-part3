module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes1_02Upper : List Rows := [[5, 15, 55, 103], [5, 15, 55, 107], [5, 15, 55, 111], [5, 15, 59, 99], [5, 15, 59, 103], [5, 15, 59, 107], [5, 15, 59, 111], [5, 15, 63, 99], [5, 15, 63, 103], [5, 15, 63, 107], [5, 15, 63, 111], [5, 15, 99], [5, 15, 103], [5, 15, 107], [5, 15, 111], [5, 39], [5, 43], [5, 47], [5, 59, 59, 71, 99], [5, 59, 59, 71, 103], [5, 59, 59, 71, 107], [5, 59, 59, 71, 111], [5, 59, 59, 75, 103], [5, 59, 59, 75, 111], [5, 59, 59, 79, 99], [5, 59, 59, 79, 103], [5, 59, 59, 79, 107], [5, 59, 59, 79, 111], [5, 59, 59, 99], [5, 59, 59, 103], [5, 59, 59, 107], [5, 59, 59, 111], [5, 59, 63, 71, 99], [5, 59, 63, 71, 103], [5, 59, 63, 71, 107], [5, 59, 63, 71, 111], [5, 59, 63, 75, 99], [5, 59, 63, 75, 103], [5, 59, 63, 75, 107], [5, 59, 63, 75, 111], [5, 59, 63, 79, 99], [5, 59, 63, 79, 103], [5, 59, 63, 79, 107], [5, 59, 63, 79, 111], [5, 59, 63, 99], [5, 59, 63, 103], [5, 59, 63, 107], [5, 59, 63, 111], [5, 59, 71, 99], [5, 59, 71, 103], [5, 59, 71, 107], [5, 59, 71, 111], [5, 59, 75, 99], [5, 59, 75, 103], [5, 59, 75, 107], [5, 59, 75, 111], [5, 59, 79, 99], [5, 59, 79, 103], [5, 59, 79, 107], [5, 59, 79, 111], [5, 59, 99], [5, 59, 103], [5, 59, 107], [5, 59, 111], [5, 63, 63, 71, 99], [5, 63, 63, 71, 103], [5, 63, 63, 71, 107], [5, 63, 63, 71, 111], [5, 63, 63, 75, 99], [5, 63, 63, 75, 103], [5, 63, 63, 75, 107], [5, 63, 63, 75, 111], [5, 63, 63, 79, 99], [5, 63, 63, 79, 103], [5, 63, 63, 79, 107], [5, 63, 63, 79, 111], [5, 63, 63, 99], [5, 63, 63, 103], [5, 63, 63, 107], [5, 63, 63, 111], [5, 63, 71, 99], [5, 63, 71, 103], [5, 63, 71, 107], [5, 63, 71, 111], [5, 63, 75, 99], [5, 63, 75, 103], [5, 63, 75, 107], [5, 63, 75, 111], [5, 63, 79, 99], [5, 63, 79, 103], [5, 63, 79, 107], [5, 63, 79, 111], [5, 63, 99], [5, 63, 103], [5, 63, 107], [5, 63, 111]]

def lowDim345Lower3333Prefixes1_02 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes1_02Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm1⟩)

private theorem lowDim345Lower3333Prefixes1_02Checked :
    lowDim345Lower3333Prefixes1_02Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm1) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes1_02Valid : ∀ witness ∈ lowDim345Lower3333Prefixes1_02, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm1_perm lowDim345Lower3333Perm1_layers
    lowDim345Lower3333Perm1_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes1_02Checked upper prior)

#print axioms lowDim345Lower3333Prefixes1_02Valid

end FiniteTopology.HighTarget
