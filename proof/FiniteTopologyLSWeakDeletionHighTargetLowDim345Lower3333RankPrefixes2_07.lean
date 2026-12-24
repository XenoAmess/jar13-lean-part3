module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes2_07Upper : List Rows := [[7, 59, 83], [7, 59, 87], [7, 59, 91, 91, 119], [7, 59, 91, 95, 115], [7, 59, 91, 95, 119], [7, 59, 91, 99, 119], [7, 59, 91, 103, 115], [7, 59, 91, 103, 119], [7, 59, 91, 115], [7, 59, 91, 119], [7, 59, 95, 95, 115], [7, 59, 95, 95, 119], [7, 59, 95, 99, 115], [7, 59, 95, 99, 119], [7, 59, 95, 103, 115], [7, 59, 95, 103, 119], [7, 59, 95, 115], [7, 59, 95, 119], [7, 59, 115], [7, 59, 119], [7, 63, 63, 71, 83], [7, 63, 63, 71, 87], [7, 63, 63, 71, 115], [7, 63, 63, 71, 119], [7, 63, 63, 83], [7, 63, 63, 87], [7, 63, 63, 91, 115], [7, 63, 63, 91, 119], [7, 63, 63, 95, 115], [7, 63, 63, 95, 119], [7, 63, 63, 115], [7, 63, 63, 119], [7, 63, 71, 83], [7, 63, 71, 87], [7, 63, 71, 91, 115], [7, 63, 71, 91, 119], [7, 63, 71, 95, 115], [7, 63, 71, 95, 119], [7, 63, 71, 115], [7, 63, 71, 119], [7, 63, 83], [7, 63, 87], [7, 63, 91, 91, 115], [7, 63, 91, 91, 119], [7, 63, 91, 95, 115], [7, 63, 91, 95, 119], [7, 63, 91, 99, 115], [7, 63, 91, 99, 119], [7, 63, 91, 103, 115], [7, 63, 91, 103, 119], [7, 63, 91, 115], [7, 63, 91, 119], [7, 63, 95, 95, 115], [7, 63, 95, 95, 119], [7, 63, 95, 99, 115], [7, 63, 95, 99, 119], [7, 63, 95, 103, 115], [7, 63, 95, 103, 119], [7, 63, 95, 115], [7, 63, 95, 119], [7, 63, 115], [7, 63, 119], [7, 115], [7, 119], [23], [27, 27, 27, 103, 119], [27, 27, 27, 119], [27, 27, 31, 99, 119], [27, 27, 31, 103, 115], [27, 27, 31, 103, 119], [27, 27, 31, 115], [27, 27, 31, 119], [27, 27, 39, 71, 115], [27, 27, 39, 71, 119], [27, 27, 39, 83], [27, 27, 39, 87], [27, 27, 39, 91, 119], [27, 27, 39, 95, 115], [27, 27, 39, 95, 119], [27, 27, 39, 99, 119], [27, 27, 39, 103, 115], [27, 27, 39, 103, 119], [27, 27, 39, 115], [27, 27, 39, 119], [27, 27, 51], [27, 27, 55], [27, 27, 59, 71, 119], [27, 27, 59, 87], [27, 27, 59, 95, 119], [27, 27, 59, 103, 119], [27, 27, 59, 119], [27, 27, 63, 71, 115], [27, 27, 63, 71, 119], [27, 27, 63, 83], [27, 27, 63, 87], [27, 27, 63, 91, 119]]

def lowDim345Lower3333Prefixes2_07 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes2_07Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm2⟩)

private theorem lowDim345Lower3333Prefixes2_07Checked :
    lowDim345Lower3333Prefixes2_07Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm2) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes2_07Valid : ∀ witness ∈ lowDim345Lower3333Prefixes2_07, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm2_perm lowDim345Lower3333Perm2_layers
    lowDim345Lower3333Perm2_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes2_07Checked upper prior)

#print axioms lowDim345Lower3333Prefixes2_07Valid

end FiniteTopology.HighTarget
