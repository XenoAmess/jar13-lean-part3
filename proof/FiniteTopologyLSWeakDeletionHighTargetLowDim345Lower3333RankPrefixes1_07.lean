module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes1_07Upper : List Rows := [[59, 59, 63, 79, 99], [59, 59, 63, 79, 103], [59, 59, 63, 79, 107], [59, 59, 63, 79, 111], [59, 59, 63, 99], [59, 59, 63, 103], [59, 59, 63, 107], [59, 59, 63, 111], [59, 59, 71, 71, 99], [59, 59, 71, 71, 103], [59, 59, 71, 71, 107], [59, 59, 71, 71, 111], [59, 59, 71, 75, 103], [59, 59, 71, 75, 111], [59, 59, 71, 79, 99], [59, 59, 71, 79, 103], [59, 59, 71, 79, 107], [59, 59, 71, 79, 111], [59, 59, 71, 99], [59, 59, 71, 103], [59, 59, 71, 107], [59, 59, 71, 111], [59, 59, 75, 79, 103], [59, 59, 75, 79, 111], [59, 59, 75, 103], [59, 59, 75, 111], [59, 59, 79, 79, 99], [59, 59, 79, 79, 103], [59, 59, 79, 79, 107], [59, 59, 79, 79, 111], [59, 59, 79, 99], [59, 59, 79, 103], [59, 59, 79, 107], [59, 59, 79, 111], [59, 59, 99], [59, 59, 103], [59, 59, 107], [59, 59, 111], [59, 63, 63, 71, 99], [59, 63, 63, 71, 103], [59, 63, 63, 71, 107], [59, 63, 63, 71, 111], [59, 63, 63, 75, 99], [59, 63, 63, 75, 103], [59, 63, 63, 75, 107], [59, 63, 63, 75, 111], [59, 63, 63, 79, 99], [59, 63, 63, 79, 103], [59, 63, 63, 79, 107], [59, 63, 63, 79, 111], [59, 63, 63, 99], [59, 63, 63, 103], [59, 63, 63, 107], [59, 63, 63, 111], [59, 63, 71, 71, 99], [59, 63, 71, 71, 103], [59, 63, 71, 71, 107], [59, 63, 71, 71, 111], [59, 63, 71, 75, 99], [59, 63, 71, 75, 103], [59, 63, 71, 75, 107], [59, 63, 71, 75, 111], [59, 63, 71, 79, 99], [59, 63, 71, 79, 103], [59, 63, 71, 79, 107], [59, 63, 71, 79, 111], [59, 63, 71, 99], [59, 63, 71, 103], [59, 63, 71, 107], [59, 63, 71, 111], [59, 63, 75, 75, 103], [59, 63, 75, 75, 111], [59, 63, 75, 79, 99], [59, 63, 75, 79, 103], [59, 63, 75, 79, 107], [59, 63, 75, 79, 111], [59, 63, 75, 99], [59, 63, 75, 103], [59, 63, 75, 107], [59, 63, 75, 111], [59, 63, 79, 79, 99], [59, 63, 79, 79, 103], [59, 63, 79, 79, 107], [59, 63, 79, 79, 111], [59, 63, 79, 99], [59, 63, 79, 103], [59, 63, 79, 107], [59, 63, 79, 111], [59, 63, 99], [59, 63, 103], [59, 63, 107], [59, 63, 111], [59, 71, 71, 99], [59, 71, 71, 103], [59, 71, 71, 107], [59, 71, 71, 111]]

def lowDim345Lower3333Prefixes1_07 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes1_07Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm1⟩)

private theorem lowDim345Lower3333Prefixes1_07Checked :
    lowDim345Lower3333Prefixes1_07Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm1) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes1_07Valid : ∀ witness ∈ lowDim345Lower3333Prefixes1_07, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm1_perm lowDim345Lower3333Perm1_layers
    lowDim345Lower3333Perm1_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes1_07Checked upper prior)

#print axioms lowDim345Lower3333Prefixes1_07Valid

end FiniteTopology.HighTarget
