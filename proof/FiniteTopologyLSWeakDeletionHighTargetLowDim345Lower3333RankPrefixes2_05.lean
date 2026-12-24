module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes2_05Upper : List Rows := [[5, 63, 71, 91, 115], [5, 63, 71, 91, 119], [5, 63, 71, 95, 115], [5, 63, 71, 95, 119], [5, 63, 71, 115], [5, 63, 71, 119], [5, 63, 83], [5, 63, 87], [5, 63, 91, 91, 115], [5, 63, 91, 91, 119], [5, 63, 91, 95, 115], [5, 63, 91, 95, 119], [5, 63, 91, 99, 115], [5, 63, 91, 99, 119], [5, 63, 91, 103, 115], [5, 63, 91, 103, 119], [5, 63, 91, 115], [5, 63, 91, 119], [5, 63, 95, 95, 115], [5, 63, 95, 95, 119], [5, 63, 95, 99, 115], [5, 63, 95, 99, 119], [5, 63, 95, 103, 115], [5, 63, 95, 103, 119], [5, 63, 95, 115], [5, 63, 95, 119], [5, 63, 115], [5, 63, 119], [5, 115], [5, 119], [7, 7, 23], [7, 7, 27, 115], [7, 7, 27, 119], [7, 7, 31, 115], [7, 7, 31, 119], [7, 7, 51], [7, 7, 55], [7, 7, 59, 83], [7, 7, 59, 87], [7, 7, 59, 91, 115], [7, 7, 59, 91, 119], [7, 7, 59, 95, 115], [7, 7, 59, 95, 119], [7, 7, 59, 115], [7, 7, 59, 119], [7, 7, 63, 83], [7, 7, 63, 87], [7, 7, 63, 91, 115], [7, 7, 63, 91, 119], [7, 7, 63, 95, 115], [7, 7, 63, 95, 119], [7, 7, 63, 115], [7, 7, 63, 119], [7, 7, 115], [7, 7, 119], [7, 23], [7, 27, 27, 99, 119], [7, 27, 27, 103, 115], [7, 27, 27, 103, 119], [7, 27, 27, 115], [7, 27, 27, 119], [7, 27, 31, 99, 115], [7, 27, 31, 99, 119], [7, 27, 31, 103, 115], [7, 27, 31, 103, 119], [7, 27, 31, 115], [7, 27, 31, 119], [7, 27, 39, 83], [7, 27, 39, 87], [7, 27, 39, 91, 115], [7, 27, 39, 91, 119], [7, 27, 39, 95, 115], [7, 27, 39, 95, 119], [7, 27, 39, 115], [7, 27, 39, 119], [7, 27, 51], [7, 27, 55], [7, 27, 59, 71, 115], [7, 27, 59, 71, 119], [7, 27, 59, 83], [7, 27, 59, 87], [7, 27, 59, 91, 119], [7, 27, 59, 95, 115], [7, 27, 59, 95, 119], [7, 27, 59, 99, 119], [7, 27, 59, 103, 115], [7, 27, 59, 103, 119], [7, 27, 59, 115], [7, 27, 59, 119], [7, 27, 63, 71, 115], [7, 27, 63, 71, 119], [7, 27, 63, 83], [7, 27, 63, 87], [7, 27, 63, 91, 115], [7, 27, 63, 91, 119], [7, 27, 63, 95, 115]]

def lowDim345Lower3333Prefixes2_05 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes2_05Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm2⟩)

private theorem lowDim345Lower3333Prefixes2_05Checked :
    lowDim345Lower3333Prefixes2_05Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm2) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes2_05Valid : ∀ witness ∈ lowDim345Lower3333Prefixes2_05, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm2_perm lowDim345Lower3333Perm2_layers
    lowDim345Lower3333Perm2_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes2_05Checked upper prior)

#print axioms lowDim345Lower3333Prefixes2_05Valid

end FiniteTopology.HighTarget
