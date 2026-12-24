module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes2_02Upper : List Rows := [[3, 63, 63, 71, 83], [3, 63, 63, 71, 87], [3, 63, 63, 71, 115], [3, 63, 63, 71, 119], [3, 63, 63, 83], [3, 63, 63, 87], [3, 63, 63, 91, 115], [3, 63, 63, 91, 119], [3, 63, 63, 95, 115], [3, 63, 63, 95, 119], [3, 63, 63, 115], [3, 63, 63, 119], [3, 63, 71, 83], [3, 63, 71, 87], [3, 63, 71, 91, 115], [3, 63, 71, 91, 119], [3, 63, 71, 95, 115], [3, 63, 71, 95, 119], [3, 63, 71, 115], [3, 63, 71, 119], [3, 63, 83], [3, 63, 87], [3, 63, 91, 91, 119], [3, 63, 91, 95, 115], [3, 63, 91, 95, 119], [3, 63, 91, 99, 119], [3, 63, 91, 103, 115], [3, 63, 91, 103, 119], [3, 63, 91, 115], [3, 63, 91, 119], [3, 63, 95, 95, 115], [3, 63, 95, 95, 119], [3, 63, 95, 99, 115], [3, 63, 95, 99, 119], [3, 63, 95, 103, 115], [3, 63, 95, 103, 119], [3, 63, 95, 115], [3, 63, 95, 119], [3, 63, 115], [3, 63, 119], [3, 115], [3, 119], [5, 5, 23], [5, 5, 27, 115], [5, 5, 27, 119], [5, 5, 31, 115], [5, 5, 31, 119], [5, 5, 51], [5, 5, 55], [5, 5, 59, 83], [5, 5, 59, 87], [5, 5, 59, 91, 115], [5, 5, 59, 91, 119], [5, 5, 59, 95, 115], [5, 5, 59, 95, 119], [5, 5, 59, 115], [5, 5, 59, 119], [5, 5, 63, 83], [5, 5, 63, 87], [5, 5, 63, 91, 115], [5, 5, 63, 91, 119], [5, 5, 63, 95, 115], [5, 5, 63, 95, 119], [5, 5, 63, 115], [5, 5, 63, 119], [5, 5, 115], [5, 5, 119], [5, 6, 23], [5, 6, 27, 115], [5, 6, 27, 119], [5, 6, 31, 115], [5, 6, 31, 119], [5, 6, 51], [5, 6, 55], [5, 6, 59, 83], [5, 6, 59, 87], [5, 6, 59, 91, 115], [5, 6, 59, 91, 119], [5, 6, 59, 95, 115], [5, 6, 59, 95, 119], [5, 6, 59, 115], [5, 6, 59, 119], [5, 6, 63, 83], [5, 6, 63, 87], [5, 6, 63, 91, 115], [5, 6, 63, 91, 119], [5, 6, 63, 95, 115], [5, 6, 63, 95, 119], [5, 6, 63, 115], [5, 6, 63, 119], [5, 6, 115], [5, 6, 119], [5, 7, 23], [5, 7, 27, 115], [5, 7, 27, 119], [5, 7, 31, 115]]

def lowDim345Lower3333Prefixes2_02 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes2_02Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm2⟩)

private theorem lowDim345Lower3333Prefixes2_02Checked :
    lowDim345Lower3333Prefixes2_02Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm2) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes2_02Valid : ∀ witness ∈ lowDim345Lower3333Prefixes2_02, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm2_perm lowDim345Lower3333Perm2_layers
    lowDim345Lower3333Perm2_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes2_02Checked upper prior)

#print axioms lowDim345Lower3333Prefixes2_02Valid

end FiniteTopology.HighTarget
