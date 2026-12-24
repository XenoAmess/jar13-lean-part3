module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes1_04Upper : List Rows := [[7, 63, 63, 75, 103], [7, 63, 63, 75, 107], [7, 63, 63, 75, 111], [7, 63, 63, 79, 99], [7, 63, 63, 79, 103], [7, 63, 63, 79, 107], [7, 63, 63, 79, 111], [7, 63, 63, 99], [7, 63, 63, 103], [7, 63, 63, 107], [7, 63, 63, 111], [7, 63, 71, 99], [7, 63, 71, 103], [7, 63, 71, 107], [7, 63, 71, 111], [7, 63, 75, 99], [7, 63, 75, 103], [7, 63, 75, 107], [7, 63, 75, 111], [7, 63, 79, 99], [7, 63, 79, 103], [7, 63, 79, 107], [7, 63, 79, 111], [7, 63, 99], [7, 63, 103], [7, 63, 107], [7, 63, 111], [7, 99], [7, 103], [7, 107], [7, 111], [15, 15, 39], [15, 15, 43], [15, 15, 47], [15, 15, 51, 99], [15, 15, 51, 103], [15, 15, 51, 107], [15, 15, 51, 111], [15, 15, 55, 99], [15, 15, 55, 103], [15, 15, 55, 107], [15, 15, 55, 111], [15, 15, 59, 99], [15, 15, 59, 103], [15, 15, 59, 107], [15, 15, 59, 111], [15, 15, 63, 99], [15, 15, 63, 103], [15, 15, 63, 107], [15, 15, 63, 111], [15, 15, 99], [15, 15, 103], [15, 15, 107], [15, 15, 111], [15, 39], [15, 43], [15, 47], [15, 51, 51, 71, 107], [15, 51, 51, 71, 111], [15, 51, 51, 75, 103], [15, 51, 51, 75, 111], [15, 51, 51, 79, 99], [15, 51, 51, 79, 103], [15, 51, 51, 79, 107], [15, 51, 51, 79, 111], [15, 51, 51, 99], [15, 51, 51, 103], [15, 51, 51, 107], [15, 51, 51, 111], [15, 51, 55, 71, 107], [15, 51, 55, 71, 111], [15, 51, 55, 75, 99], [15, 51, 55, 75, 103], [15, 51, 55, 75, 107], [15, 51, 55, 75, 111], [15, 51, 55, 79, 99], [15, 51, 55, 79, 103], [15, 51, 55, 79, 107], [15, 51, 55, 79, 111], [15, 51, 55, 99], [15, 51, 55, 103], [15, 51, 55, 107], [15, 51, 55, 111], [15, 51, 59, 71, 99], [15, 51, 59, 71, 103], [15, 51, 59, 71, 107], [15, 51, 59, 71, 111], [15, 51, 59, 75, 103], [15, 51, 59, 75, 111], [15, 51, 59, 79, 99], [15, 51, 59, 79, 103], [15, 51, 59, 79, 107], [15, 51, 59, 79, 111], [15, 51, 59, 99], [15, 51, 59, 103], [15, 51, 59, 107]]

def lowDim345Lower3333Prefixes1_04 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes1_04Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm1⟩)

private theorem lowDim345Lower3333Prefixes1_04Checked :
    lowDim345Lower3333Prefixes1_04Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm1) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes1_04Valid : ∀ witness ∈ lowDim345Lower3333Prefixes1_04, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm1_perm lowDim345Lower3333Perm1_layers
    lowDim345Lower3333Perm1_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes1_04Checked upper prior)

#print axioms lowDim345Lower3333Prefixes1_04Valid

end FiniteTopology.HighTarget
