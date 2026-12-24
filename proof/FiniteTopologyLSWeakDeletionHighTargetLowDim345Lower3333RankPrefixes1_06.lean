module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes1_06Upper : List Rows := [[15, 59, 59, 71, 103], [15, 59, 59, 71, 107], [15, 59, 59, 71, 111], [15, 59, 59, 75, 103], [15, 59, 59, 75, 111], [15, 59, 59, 79, 99], [15, 59, 59, 79, 103], [15, 59, 59, 79, 107], [15, 59, 59, 79, 111], [15, 59, 59, 99], [15, 59, 59, 103], [15, 59, 59, 107], [15, 59, 59, 111], [15, 59, 63, 71, 99], [15, 59, 63, 71, 103], [15, 59, 63, 71, 107], [15, 59, 63, 71, 111], [15, 59, 63, 75, 99], [15, 59, 63, 75, 103], [15, 59, 63, 75, 107], [15, 59, 63, 75, 111], [15, 59, 63, 79, 99], [15, 59, 63, 79, 103], [15, 59, 63, 79, 107], [15, 59, 63, 79, 111], [15, 59, 63, 99], [15, 59, 63, 103], [15, 59, 63, 107], [15, 59, 63, 111], [15, 59, 71, 99], [15, 59, 71, 103], [15, 59, 71, 107], [15, 59, 71, 111], [15, 59, 75, 99], [15, 59, 75, 103], [15, 59, 75, 107], [15, 59, 75, 111], [15, 59, 79, 99], [15, 59, 79, 103], [15, 59, 79, 107], [15, 59, 79, 111], [15, 59, 99], [15, 59, 103], [15, 59, 107], [15, 59, 111], [15, 63, 63, 71, 99], [15, 63, 63, 71, 103], [15, 63, 63, 71, 107], [15, 63, 63, 71, 111], [15, 63, 63, 75, 99], [15, 63, 63, 75, 103], [15, 63, 63, 75, 107], [15, 63, 63, 75, 111], [15, 63, 63, 79, 99], [15, 63, 63, 79, 103], [15, 63, 63, 79, 107], [15, 63, 63, 79, 111], [15, 63, 63, 99], [15, 63, 63, 103], [15, 63, 63, 107], [15, 63, 63, 111], [15, 63, 71, 99], [15, 63, 71, 103], [15, 63, 71, 107], [15, 63, 71, 111], [15, 63, 75, 99], [15, 63, 75, 103], [15, 63, 75, 107], [15, 63, 75, 111], [15, 63, 79, 99], [15, 63, 79, 103], [15, 63, 79, 107], [15, 63, 79, 111], [15, 63, 99], [15, 63, 103], [15, 63, 107], [15, 63, 111], [15, 99], [15, 103], [15, 107], [15, 111], [39], [43], [47], [59, 59, 59, 71, 103], [59, 59, 59, 71, 111], [59, 59, 59, 79, 103], [59, 59, 59, 79, 111], [59, 59, 59, 103], [59, 59, 59, 111], [59, 59, 63, 71, 99], [59, 59, 63, 71, 103], [59, 59, 63, 71, 107], [59, 59, 63, 71, 111], [59, 59, 63, 75, 103], [59, 59, 63, 75, 111]]

def lowDim345Lower3333Prefixes1_06 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes1_06Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm1⟩)

private theorem lowDim345Lower3333Prefixes1_06Checked :
    lowDim345Lower3333Prefixes1_06Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm1) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes1_06Valid : ∀ witness ∈ lowDim345Lower3333Prefixes1_06, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm1_perm lowDim345Lower3333Perm1_layers
    lowDim345Lower3333Perm1_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes1_06Checked upper prior)

#print axioms lowDim345Lower3333Prefixes1_06Valid

end FiniteTopology.HighTarget
