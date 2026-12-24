module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes2_01Upper : List Rows := [[3, 27, 63, 103, 115], [3, 27, 63, 103, 119], [3, 27, 63, 115], [3, 27, 63, 119], [3, 27, 99, 119], [3, 27, 103, 115], [3, 27, 103, 119], [3, 27, 115], [3, 27, 119], [3, 31, 31, 99, 115], [3, 31, 31, 99, 119], [3, 31, 31, 103, 115], [3, 31, 31, 103, 119], [3, 31, 31, 115], [3, 31, 31, 119], [3, 31, 39, 83], [3, 31, 39, 87], [3, 31, 39, 91, 115], [3, 31, 39, 91, 119], [3, 31, 39, 95, 115], [3, 31, 39, 95, 119], [3, 31, 39, 115], [3, 31, 39, 119], [3, 31, 51], [3, 31, 55], [3, 31, 59, 71, 115], [3, 31, 59, 71, 119], [3, 31, 59, 83], [3, 31, 59, 87], [3, 31, 59, 91, 119], [3, 31, 59, 95, 115], [3, 31, 59, 95, 119], [3, 31, 59, 99, 119], [3, 31, 59, 103, 115], [3, 31, 59, 103, 119], [3, 31, 59, 115], [3, 31, 59, 119], [3, 31, 63, 71, 115], [3, 31, 63, 71, 119], [3, 31, 63, 83], [3, 31, 63, 87], [3, 31, 63, 91, 115], [3, 31, 63, 91, 119], [3, 31, 63, 95, 115], [3, 31, 63, 95, 119], [3, 31, 63, 99, 115], [3, 31, 63, 99, 119], [3, 31, 63, 103, 115], [3, 31, 63, 103, 119], [3, 31, 63, 115], [3, 31, 63, 119], [3, 31, 99, 115], [3, 31, 99, 119], [3, 31, 103, 115], [3, 31, 103, 119], [3, 31, 115], [3, 31, 119], [3, 51], [3, 55], [3, 59, 59, 71, 87], [3, 59, 59, 71, 119], [3, 59, 59, 87], [3, 59, 59, 95, 119], [3, 59, 59, 119], [3, 59, 63, 71, 83], [3, 59, 63, 71, 87], [3, 59, 63, 71, 115], [3, 59, 63, 71, 119], [3, 59, 63, 83], [3, 59, 63, 87], [3, 59, 63, 91, 119], [3, 59, 63, 95, 115], [3, 59, 63, 95, 119], [3, 59, 63, 115], [3, 59, 63, 119], [3, 59, 71, 83], [3, 59, 71, 87], [3, 59, 71, 91, 119], [3, 59, 71, 95, 115], [3, 59, 71, 95, 119], [3, 59, 71, 115], [3, 59, 71, 119], [3, 59, 83], [3, 59, 87], [3, 59, 91, 95, 119], [3, 59, 91, 103, 119], [3, 59, 91, 119], [3, 59, 95, 95, 115], [3, 59, 95, 95, 119], [3, 59, 95, 99, 119], [3, 59, 95, 103, 115], [3, 59, 95, 103, 119], [3, 59, 95, 115], [3, 59, 95, 119], [3, 59, 115], [3, 59, 119]]

def lowDim345Lower3333Prefixes2_01 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes2_01Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm2⟩)

private theorem lowDim345Lower3333Prefixes2_01Checked :
    lowDim345Lower3333Prefixes2_01Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm2) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes2_01Valid : ∀ witness ∈ lowDim345Lower3333Prefixes2_01, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm2_perm lowDim345Lower3333Perm2_layers
    lowDim345Lower3333Perm2_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes2_01Checked upper prior)

#print axioms lowDim345Lower3333Prefixes2_01Valid

end FiniteTopology.HighTarget
