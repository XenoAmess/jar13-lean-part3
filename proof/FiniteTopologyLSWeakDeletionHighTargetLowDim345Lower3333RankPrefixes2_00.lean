module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes2_00Upper : List Rows := [[3, 3, 23], [3, 3, 27, 119], [3, 3, 31, 115], [3, 3, 31, 119], [3, 3, 51], [3, 3, 55], [3, 3, 59, 87], [3, 3, 59, 95, 119], [3, 3, 59, 119], [3, 3, 63, 83], [3, 3, 63, 87], [3, 3, 63, 91, 119], [3, 3, 63, 95, 115], [3, 3, 63, 95, 119], [3, 3, 63, 115], [3, 3, 63, 119], [3, 3, 115], [3, 3, 119], [3, 5, 23], [3, 5, 27, 115], [3, 5, 27, 119], [3, 5, 31, 115], [3, 5, 31, 119], [3, 5, 51], [3, 5, 55], [3, 5, 59, 83], [3, 5, 59, 87], [3, 5, 59, 91, 119], [3, 5, 59, 95, 115], [3, 5, 59, 95, 119], [3, 5, 59, 115], [3, 5, 59, 119], [3, 5, 63, 83], [3, 5, 63, 87], [3, 5, 63, 91, 115], [3, 5, 63, 91, 119], [3, 5, 63, 95, 115], [3, 5, 63, 95, 119], [3, 5, 63, 115], [3, 5, 63, 119], [3, 5, 115], [3, 5, 119], [3, 7, 23], [3, 7, 27, 115], [3, 7, 27, 119], [3, 7, 31, 115], [3, 7, 31, 119], [3, 7, 51], [3, 7, 55], [3, 7, 59, 83], [3, 7, 59, 87], [3, 7, 59, 91, 119], [3, 7, 59, 95, 115], [3, 7, 59, 95, 119], [3, 7, 59, 115], [3, 7, 59, 119], [3, 7, 63, 83], [3, 7, 63, 87], [3, 7, 63, 91, 115], [3, 7, 63, 91, 119], [3, 7, 63, 95, 115], [3, 7, 63, 95, 119], [3, 7, 63, 115], [3, 7, 63, 119], [3, 7, 115], [3, 7, 119], [3, 23], [3, 27, 27, 103, 119], [3, 27, 27, 119], [3, 27, 31, 99, 119], [3, 27, 31, 103, 115], [3, 27, 31, 103, 119], [3, 27, 31, 115], [3, 27, 31, 119], [3, 27, 39, 83], [3, 27, 39, 87], [3, 27, 39, 91, 119], [3, 27, 39, 95, 115], [3, 27, 39, 95, 119], [3, 27, 39, 115], [3, 27, 39, 119], [3, 27, 51], [3, 27, 55], [3, 27, 59, 71, 119], [3, 27, 59, 87], [3, 27, 59, 95, 119], [3, 27, 59, 103, 119], [3, 27, 59, 119], [3, 27, 63, 71, 115], [3, 27, 63, 71, 119], [3, 27, 63, 83], [3, 27, 63, 87], [3, 27, 63, 91, 119], [3, 27, 63, 95, 115], [3, 27, 63, 95, 119], [3, 27, 63, 99, 119]]

def lowDim345Lower3333Prefixes2_00 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes2_00Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm2⟩)

private theorem lowDim345Lower3333Prefixes2_00Checked :
    lowDim345Lower3333Prefixes2_00Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm2) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes2_00Valid : ∀ witness ∈ lowDim345Lower3333Prefixes2_00, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm2_perm lowDim345Lower3333Perm2_layers
    lowDim345Lower3333Perm2_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes2_00Checked upper prior)

#print axioms lowDim345Lower3333Prefixes2_00Valid

end FiniteTopology.HighTarget
