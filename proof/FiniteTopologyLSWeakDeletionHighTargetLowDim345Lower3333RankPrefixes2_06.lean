module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes2_06Upper : List Rows := [[7, 27, 63, 95, 119], [7, 27, 63, 99, 115], [7, 27, 63, 99, 119], [7, 27, 63, 103, 115], [7, 27, 63, 103, 119], [7, 27, 63, 115], [7, 27, 63, 119], [7, 27, 99, 115], [7, 27, 99, 119], [7, 27, 103, 115], [7, 27, 103, 119], [7, 27, 115], [7, 27, 119], [7, 31, 31, 99, 115], [7, 31, 31, 99, 119], [7, 31, 31, 103, 115], [7, 31, 31, 103, 119], [7, 31, 31, 115], [7, 31, 31, 119], [7, 31, 39, 83], [7, 31, 39, 87], [7, 31, 39, 91, 115], [7, 31, 39, 91, 119], [7, 31, 39, 95, 115], [7, 31, 39, 95, 119], [7, 31, 39, 115], [7, 31, 39, 119], [7, 31, 51], [7, 31, 55], [7, 31, 59, 71, 115], [7, 31, 59, 71, 119], [7, 31, 59, 83], [7, 31, 59, 87], [7, 31, 59, 91, 115], [7, 31, 59, 91, 119], [7, 31, 59, 95, 115], [7, 31, 59, 95, 119], [7, 31, 59, 99, 115], [7, 31, 59, 99, 119], [7, 31, 59, 103, 115], [7, 31, 59, 103, 119], [7, 31, 59, 115], [7, 31, 59, 119], [7, 31, 63, 71, 115], [7, 31, 63, 71, 119], [7, 31, 63, 83], [7, 31, 63, 87], [7, 31, 63, 91, 115], [7, 31, 63, 91, 119], [7, 31, 63, 95, 115], [7, 31, 63, 95, 119], [7, 31, 63, 99, 115], [7, 31, 63, 99, 119], [7, 31, 63, 103, 115], [7, 31, 63, 103, 119], [7, 31, 63, 115], [7, 31, 63, 119], [7, 31, 99, 115], [7, 31, 99, 119], [7, 31, 103, 115], [7, 31, 103, 119], [7, 31, 115], [7, 31, 119], [7, 51], [7, 55], [7, 59, 59, 71, 83], [7, 59, 59, 71, 87], [7, 59, 59, 71, 115], [7, 59, 59, 71, 119], [7, 59, 59, 83], [7, 59, 59, 87], [7, 59, 59, 91, 119], [7, 59, 59, 95, 115], [7, 59, 59, 95, 119], [7, 59, 59, 115], [7, 59, 59, 119], [7, 59, 63, 71, 83], [7, 59, 63, 71, 87], [7, 59, 63, 71, 115], [7, 59, 63, 71, 119], [7, 59, 63, 83], [7, 59, 63, 87], [7, 59, 63, 91, 115], [7, 59, 63, 91, 119], [7, 59, 63, 95, 115], [7, 59, 63, 95, 119], [7, 59, 63, 115], [7, 59, 63, 119], [7, 59, 71, 83], [7, 59, 71, 87], [7, 59, 71, 91, 115], [7, 59, 71, 91, 119], [7, 59, 71, 95, 115], [7, 59, 71, 95, 119], [7, 59, 71, 115], [7, 59, 71, 119]]

def lowDim345Lower3333Prefixes2_06 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes2_06Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm2⟩)

private theorem lowDim345Lower3333Prefixes2_06Checked :
    lowDim345Lower3333Prefixes2_06Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm2) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes2_06Valid : ∀ witness ∈ lowDim345Lower3333Prefixes2_06, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm2_perm lowDim345Lower3333Perm2_layers
    lowDim345Lower3333Perm2_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes2_06Checked upper prior)

#print axioms lowDim345Lower3333Prefixes2_06Valid

end FiniteTopology.HighTarget
