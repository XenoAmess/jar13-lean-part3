module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes2_13Upper : List Rows := [[31, 59, 103, 119], [31, 59, 115], [31, 59, 119], [31, 63, 63, 71, 83], [31, 63, 63, 71, 87], [31, 63, 63, 71, 115], [31, 63, 63, 71, 119], [31, 63, 63, 83], [31, 63, 63, 87], [31, 63, 63, 91, 115], [31, 63, 63, 91, 119], [31, 63, 63, 95, 115], [31, 63, 63, 95, 119], [31, 63, 63, 99, 115], [31, 63, 63, 99, 119], [31, 63, 63, 103, 115], [31, 63, 63, 103, 119], [31, 63, 63, 115], [31, 63, 63, 119], [31, 63, 71, 71, 115], [31, 63, 71, 71, 119], [31, 63, 71, 83], [31, 63, 71, 87], [31, 63, 71, 91, 115], [31, 63, 71, 91, 119], [31, 63, 71, 95, 115], [31, 63, 71, 95, 119], [31, 63, 71, 99, 115], [31, 63, 71, 99, 119], [31, 63, 71, 103, 115], [31, 63, 71, 103, 119], [31, 63, 71, 115], [31, 63, 71, 119], [31, 63, 83], [31, 63, 87], [31, 63, 91, 91, 115], [31, 63, 91, 91, 119], [31, 63, 91, 95, 115], [31, 63, 91, 95, 119], [31, 63, 91, 99, 115], [31, 63, 91, 99, 119], [31, 63, 91, 103, 115], [31, 63, 91, 103, 119], [31, 63, 91, 115], [31, 63, 91, 119], [31, 63, 95, 95, 115], [31, 63, 95, 95, 119], [31, 63, 95, 99, 115], [31, 63, 95, 99, 119], [31, 63, 95, 103, 115], [31, 63, 95, 103, 119], [31, 63, 95, 115], [31, 63, 95, 119], [31, 63, 99, 99, 115], [31, 63, 99, 99, 119], [31, 63, 99, 103, 115], [31, 63, 99, 103, 119], [31, 63, 99, 115], [31, 63, 99, 119], [31, 63, 103, 103, 115], [31, 63, 103, 103, 119], [31, 63, 103, 115], [31, 63, 103, 119], [31, 63, 115], [31, 63, 119], [31, 99, 99, 115], [31, 99, 99, 119], [31, 99, 103, 115], [31, 99, 103, 119], [31, 99, 115], [31, 99, 119], [31, 103, 103, 115], [31, 103, 103, 119], [31, 103, 115], [31, 103, 119], [31, 115], [31, 119], [51], [55], [59, 59, 59, 71, 87], [59, 59, 59, 71, 119], [59, 59, 59, 87], [59, 59, 59, 95, 119], [59, 59, 59, 119], [59, 59, 63, 71, 83], [59, 59, 63, 71, 87], [59, 59, 63, 71, 115], [59, 59, 63, 71, 119], [59, 59, 63, 83], [59, 59, 63, 87], [59, 59, 63, 91, 119], [59, 59, 63, 95, 115], [59, 59, 63, 95, 119], [59, 59, 63, 115], [59, 59, 63, 119], [59, 59, 71, 71, 83]]

def lowDim345Lower3333Prefixes2_13 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes2_13Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm2⟩)

private theorem lowDim345Lower3333Prefixes2_13Checked :
    lowDim345Lower3333Prefixes2_13Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm2) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes2_13Valid : ∀ witness ∈ lowDim345Lower3333Prefixes2_13, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm2_perm lowDim345Lower3333Perm2_layers
    lowDim345Lower3333Perm2_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes2_13Checked upper prior)

#print axioms lowDim345Lower3333Prefixes2_13Valid

end FiniteTopology.HighTarget
