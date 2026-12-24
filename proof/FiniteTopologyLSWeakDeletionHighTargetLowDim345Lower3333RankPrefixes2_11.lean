module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes2_11Upper : List Rows := [[31, 31, 39, 115], [31, 31, 39, 119], [31, 31, 51], [31, 31, 55], [31, 31, 59, 71, 115], [31, 31, 59, 71, 119], [31, 31, 59, 83], [31, 31, 59, 87], [31, 31, 59, 91, 115], [31, 31, 59, 91, 119], [31, 31, 59, 95, 115], [31, 31, 59, 95, 119], [31, 31, 59, 99, 115], [31, 31, 59, 99, 119], [31, 31, 59, 103, 115], [31, 31, 59, 103, 119], [31, 31, 59, 115], [31, 31, 59, 119], [31, 31, 63, 71, 115], [31, 31, 63, 71, 119], [31, 31, 63, 83], [31, 31, 63, 87], [31, 31, 63, 91, 115], [31, 31, 63, 91, 119], [31, 31, 63, 95, 115], [31, 31, 63, 95, 119], [31, 31, 63, 99, 115], [31, 31, 63, 99, 119], [31, 31, 63, 103, 115], [31, 31, 63, 103, 119], [31, 31, 63, 115], [31, 31, 63, 119], [31, 31, 99, 99, 115], [31, 31, 99, 99, 119], [31, 31, 99, 103, 115], [31, 31, 99, 103, 119], [31, 31, 99, 115], [31, 31, 99, 119], [31, 31, 103, 103, 115], [31, 31, 103, 103, 119], [31, 31, 103, 115], [31, 31, 103, 119], [31, 31, 115], [31, 31, 119], [31, 39, 39, 83], [31, 39, 39, 87], [31, 39, 39, 91, 115], [31, 39, 39, 91, 119], [31, 39, 39, 95, 115], [31, 39, 39, 95, 119], [31, 39, 39, 115], [31, 39, 39, 119], [31, 39, 51], [31, 39, 55], [31, 39, 59, 71, 83], [31, 39, 59, 71, 87], [31, 39, 59, 71, 115], [31, 39, 59, 71, 119], [31, 39, 59, 83], [31, 39, 59, 87], [31, 39, 59, 91, 115], [31, 39, 59, 91, 119], [31, 39, 59, 95, 115], [31, 39, 59, 95, 119], [31, 39, 59, 99, 115], [31, 39, 59, 99, 119], [31, 39, 59, 103, 115], [31, 39, 59, 103, 119], [31, 39, 59, 115], [31, 39, 59, 119], [31, 39, 63, 71, 83], [31, 39, 63, 71, 87], [31, 39, 63, 71, 115], [31, 39, 63, 71, 119], [31, 39, 63, 83], [31, 39, 63, 87], [31, 39, 63, 91, 115], [31, 39, 63, 91, 119], [31, 39, 63, 95, 115], [31, 39, 63, 95, 119], [31, 39, 63, 99, 115], [31, 39, 63, 99, 119], [31, 39, 63, 103, 115], [31, 39, 63, 103, 119], [31, 39, 63, 115], [31, 39, 63, 119], [31, 39, 71, 83], [31, 39, 71, 87], [31, 39, 71, 91, 115], [31, 39, 71, 91, 119], [31, 39, 71, 95, 115], [31, 39, 71, 95, 119], [31, 39, 71, 115], [31, 39, 71, 119], [31, 39, 83], [31, 39, 87]]

def lowDim345Lower3333Prefixes2_11 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes2_11Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm2⟩)

private theorem lowDim345Lower3333Prefixes2_11Checked :
    lowDim345Lower3333Prefixes2_11Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm2) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes2_11Valid : ∀ witness ∈ lowDim345Lower3333Prefixes2_11, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm2_perm lowDim345Lower3333Perm2_layers
    lowDim345Lower3333Perm2_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes2_11Checked upper prior)

#print axioms lowDim345Lower3333Prefixes2_11Valid

end FiniteTopology.HighTarget
