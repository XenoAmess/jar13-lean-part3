module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes2_10Upper : List Rows := [[27, 59, 99, 103, 119], [27, 59, 99, 119], [27, 59, 103, 103, 115], [27, 59, 103, 103, 119], [27, 59, 103, 115], [27, 59, 103, 119], [27, 59, 115], [27, 59, 119], [27, 63, 63, 71, 83], [27, 63, 63, 71, 87], [27, 63, 63, 71, 115], [27, 63, 63, 71, 119], [27, 63, 63, 83], [27, 63, 63, 87], [27, 63, 63, 91, 115], [27, 63, 63, 91, 119], [27, 63, 63, 95, 115], [27, 63, 63, 95, 119], [27, 63, 63, 99, 115], [27, 63, 63, 99, 119], [27, 63, 63, 103, 115], [27, 63, 63, 103, 119], [27, 63, 63, 115], [27, 63, 63, 119], [27, 63, 71, 71, 115], [27, 63, 71, 71, 119], [27, 63, 71, 83], [27, 63, 71, 87], [27, 63, 71, 91, 115], [27, 63, 71, 91, 119], [27, 63, 71, 95, 115], [27, 63, 71, 95, 119], [27, 63, 71, 99, 115], [27, 63, 71, 99, 119], [27, 63, 71, 103, 115], [27, 63, 71, 103, 119], [27, 63, 71, 115], [27, 63, 71, 119], [27, 63, 83], [27, 63, 87], [27, 63, 91, 91, 119], [27, 63, 91, 95, 115], [27, 63, 91, 95, 119], [27, 63, 91, 99, 119], [27, 63, 91, 103, 115], [27, 63, 91, 103, 119], [27, 63, 91, 115], [27, 63, 91, 119], [27, 63, 95, 95, 115], [27, 63, 95, 95, 119], [27, 63, 95, 99, 115], [27, 63, 95, 99, 119], [27, 63, 95, 103, 115], [27, 63, 95, 103, 119], [27, 63, 95, 115], [27, 63, 95, 119], [27, 63, 99, 99, 119], [27, 63, 99, 103, 115], [27, 63, 99, 103, 119], [27, 63, 99, 115], [27, 63, 99, 119], [27, 63, 103, 103, 115], [27, 63, 103, 103, 119], [27, 63, 103, 115], [27, 63, 103, 119], [27, 63, 115], [27, 63, 119], [27, 99, 99, 119], [27, 99, 103, 115], [27, 99, 103, 119], [27, 99, 115], [27, 99, 119], [27, 103, 103, 115], [27, 103, 103, 119], [27, 103, 115], [27, 103, 119], [27, 115], [27, 119], [31, 31, 31, 99, 115], [31, 31, 31, 99, 119], [31, 31, 31, 103, 115], [31, 31, 31, 103, 119], [31, 31, 31, 115], [31, 31, 31, 119], [31, 31, 39, 71, 115], [31, 31, 39, 71, 119], [31, 31, 39, 83], [31, 31, 39, 87], [31, 31, 39, 91, 115], [31, 31, 39, 91, 119], [31, 31, 39, 95, 115], [31, 31, 39, 95, 119], [31, 31, 39, 99, 115], [31, 31, 39, 99, 119], [31, 31, 39, 103, 115], [31, 31, 39, 103, 119]]

def lowDim345Lower3333Prefixes2_10 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes2_10Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm2⟩)

private theorem lowDim345Lower3333Prefixes2_10Checked :
    lowDim345Lower3333Prefixes2_10Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm2) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes2_10Valid : ∀ witness ∈ lowDim345Lower3333Prefixes2_10, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm2_perm lowDim345Lower3333Perm2_layers
    lowDim345Lower3333Perm2_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes2_10Checked upper prior)

#print axioms lowDim345Lower3333Prefixes2_10Valid

end FiniteTopology.HighTarget
