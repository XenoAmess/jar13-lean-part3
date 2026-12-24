module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes2_12Upper : List Rows := [[31, 39, 91, 91, 115], [31, 39, 91, 91, 119], [31, 39, 91, 95, 115], [31, 39, 91, 95, 119], [31, 39, 91, 99, 115], [31, 39, 91, 99, 119], [31, 39, 91, 103, 115], [31, 39, 91, 103, 119], [31, 39, 91, 115], [31, 39, 91, 119], [31, 39, 95, 95, 115], [31, 39, 95, 95, 119], [31, 39, 95, 99, 115], [31, 39, 95, 99, 119], [31, 39, 95, 103, 115], [31, 39, 95, 103, 119], [31, 39, 95, 115], [31, 39, 95, 119], [31, 39, 99, 115], [31, 39, 99, 119], [31, 39, 103, 115], [31, 39, 103, 119], [31, 39, 115], [31, 39, 119], [31, 51], [31, 55], [31, 59, 59, 71, 83], [31, 59, 59, 71, 87], [31, 59, 59, 71, 115], [31, 59, 59, 71, 119], [31, 59, 59, 83], [31, 59, 59, 87], [31, 59, 59, 91, 119], [31, 59, 59, 95, 115], [31, 59, 59, 95, 119], [31, 59, 59, 99, 119], [31, 59, 59, 103, 115], [31, 59, 59, 103, 119], [31, 59, 59, 115], [31, 59, 59, 119], [31, 59, 63, 71, 83], [31, 59, 63, 71, 87], [31, 59, 63, 71, 115], [31, 59, 63, 71, 119], [31, 59, 63, 83], [31, 59, 63, 87], [31, 59, 63, 91, 115], [31, 59, 63, 91, 119], [31, 59, 63, 95, 115], [31, 59, 63, 95, 119], [31, 59, 63, 99, 115], [31, 59, 63, 99, 119], [31, 59, 63, 103, 115], [31, 59, 63, 103, 119], [31, 59, 63, 115], [31, 59, 63, 119], [31, 59, 71, 71, 115], [31, 59, 71, 71, 119], [31, 59, 71, 83], [31, 59, 71, 87], [31, 59, 71, 91, 115], [31, 59, 71, 91, 119], [31, 59, 71, 95, 115], [31, 59, 71, 95, 119], [31, 59, 71, 99, 115], [31, 59, 71, 99, 119], [31, 59, 71, 103, 115], [31, 59, 71, 103, 119], [31, 59, 71, 115], [31, 59, 71, 119], [31, 59, 83], [31, 59, 87], [31, 59, 91, 91, 119], [31, 59, 91, 95, 115], [31, 59, 91, 95, 119], [31, 59, 91, 99, 119], [31, 59, 91, 103, 115], [31, 59, 91, 103, 119], [31, 59, 91, 115], [31, 59, 91, 119], [31, 59, 95, 95, 115], [31, 59, 95, 95, 119], [31, 59, 95, 99, 115], [31, 59, 95, 99, 119], [31, 59, 95, 103, 115], [31, 59, 95, 103, 119], [31, 59, 95, 115], [31, 59, 95, 119], [31, 59, 99, 99, 119], [31, 59, 99, 103, 115], [31, 59, 99, 103, 119], [31, 59, 99, 115], [31, 59, 99, 119], [31, 59, 103, 103, 115], [31, 59, 103, 103, 119], [31, 59, 103, 115]]

def lowDim345Lower3333Prefixes2_12 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes2_12Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm2⟩)

private theorem lowDim345Lower3333Prefixes2_12Checked :
    lowDim345Lower3333Prefixes2_12Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm2) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes2_12Valid : ∀ witness ∈ lowDim345Lower3333Prefixes2_12, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm2_perm lowDim345Lower3333Perm2_layers
    lowDim345Lower3333Perm2_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes2_12Checked upper prior)

#print axioms lowDim345Lower3333Prefixes2_12Valid

end FiniteTopology.HighTarget
