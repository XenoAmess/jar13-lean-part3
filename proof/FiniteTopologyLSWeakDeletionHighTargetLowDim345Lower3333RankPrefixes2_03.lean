module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes2_03Upper : List Rows := [[5, 7, 31, 119], [5, 7, 51], [5, 7, 55], [5, 7, 59, 83], [5, 7, 59, 87], [5, 7, 59, 91, 115], [5, 7, 59, 91, 119], [5, 7, 59, 95, 115], [5, 7, 59, 95, 119], [5, 7, 59, 115], [5, 7, 59, 119], [5, 7, 63, 83], [5, 7, 63, 87], [5, 7, 63, 91, 115], [5, 7, 63, 91, 119], [5, 7, 63, 95, 115], [5, 7, 63, 95, 119], [5, 7, 63, 115], [5, 7, 63, 119], [5, 7, 115], [5, 7, 119], [5, 23], [5, 27, 27, 99, 119], [5, 27, 27, 103, 115], [5, 27, 27, 103, 119], [5, 27, 27, 115], [5, 27, 27, 119], [5, 27, 31, 99, 115], [5, 27, 31, 99, 119], [5, 27, 31, 103, 115], [5, 27, 31, 103, 119], [5, 27, 31, 115], [5, 27, 31, 119], [5, 27, 39, 83], [5, 27, 39, 87], [5, 27, 39, 91, 115], [5, 27, 39, 91, 119], [5, 27, 39, 95, 115], [5, 27, 39, 95, 119], [5, 27, 39, 115], [5, 27, 39, 119], [5, 27, 51], [5, 27, 55], [5, 27, 59, 71, 115], [5, 27, 59, 71, 119], [5, 27, 59, 83], [5, 27, 59, 87], [5, 27, 59, 91, 119], [5, 27, 59, 95, 115], [5, 27, 59, 95, 119], [5, 27, 59, 99, 119], [5, 27, 59, 103, 115], [5, 27, 59, 103, 119], [5, 27, 59, 115], [5, 27, 59, 119], [5, 27, 63, 71, 115], [5, 27, 63, 71, 119], [5, 27, 63, 83], [5, 27, 63, 87], [5, 27, 63, 91, 115], [5, 27, 63, 91, 119], [5, 27, 63, 95, 115], [5, 27, 63, 95, 119], [5, 27, 63, 99, 115], [5, 27, 63, 99, 119], [5, 27, 63, 103, 115], [5, 27, 63, 103, 119], [5, 27, 63, 115], [5, 27, 63, 119], [5, 27, 99, 115], [5, 27, 99, 119], [5, 27, 103, 115], [5, 27, 103, 119], [5, 27, 115], [5, 27, 119], [5, 31, 31, 99, 115], [5, 31, 31, 99, 119], [5, 31, 31, 103, 115], [5, 31, 31, 103, 119], [5, 31, 31, 115], [5, 31, 31, 119], [5, 31, 39, 83], [5, 31, 39, 87], [5, 31, 39, 91, 115], [5, 31, 39, 91, 119], [5, 31, 39, 95, 115], [5, 31, 39, 95, 119], [5, 31, 39, 115], [5, 31, 39, 119], [5, 31, 51], [5, 31, 55], [5, 31, 59, 71, 115], [5, 31, 59, 71, 119], [5, 31, 59, 83], [5, 31, 59, 87], [5, 31, 59, 91, 115]]

def lowDim345Lower3333Prefixes2_03 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes2_03Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm2⟩)

private theorem lowDim345Lower3333Prefixes2_03Checked :
    lowDim345Lower3333Prefixes2_03Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm2) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes2_03Valid : ∀ witness ∈ lowDim345Lower3333Prefixes2_03, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm2_perm lowDim345Lower3333Perm2_layers
    lowDim345Lower3333Perm2_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes2_03Checked upper prior)

#print axioms lowDim345Lower3333Prefixes2_03Valid

end FiniteTopology.HighTarget
