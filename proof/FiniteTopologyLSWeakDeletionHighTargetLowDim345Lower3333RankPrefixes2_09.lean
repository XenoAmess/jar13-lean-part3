module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes2_09Upper : List Rows := [[27, 39, 59, 115], [27, 39, 59, 119], [27, 39, 63, 71, 83], [27, 39, 63, 71, 87], [27, 39, 63, 71, 115], [27, 39, 63, 71, 119], [27, 39, 63, 83], [27, 39, 63, 87], [27, 39, 63, 91, 115], [27, 39, 63, 91, 119], [27, 39, 63, 95, 115], [27, 39, 63, 95, 119], [27, 39, 63, 99, 115], [27, 39, 63, 99, 119], [27, 39, 63, 103, 115], [27, 39, 63, 103, 119], [27, 39, 63, 115], [27, 39, 63, 119], [27, 39, 71, 83], [27, 39, 71, 87], [27, 39, 71, 91, 115], [27, 39, 71, 91, 119], [27, 39, 71, 95, 115], [27, 39, 71, 95, 119], [27, 39, 71, 115], [27, 39, 71, 119], [27, 39, 83], [27, 39, 87], [27, 39, 91, 91, 119], [27, 39, 91, 95, 115], [27, 39, 91, 95, 119], [27, 39, 91, 99, 119], [27, 39, 91, 103, 115], [27, 39, 91, 103, 119], [27, 39, 91, 115], [27, 39, 91, 119], [27, 39, 95, 95, 115], [27, 39, 95, 95, 119], [27, 39, 95, 99, 115], [27, 39, 95, 99, 119], [27, 39, 95, 103, 115], [27, 39, 95, 103, 119], [27, 39, 95, 115], [27, 39, 95, 119], [27, 39, 99, 115], [27, 39, 99, 119], [27, 39, 103, 115], [27, 39, 103, 119], [27, 39, 115], [27, 39, 119], [27, 51], [27, 55], [27, 59, 59, 71, 87], [27, 59, 59, 71, 119], [27, 59, 59, 87], [27, 59, 59, 95, 119], [27, 59, 59, 103, 119], [27, 59, 59, 119], [27, 59, 63, 71, 83], [27, 59, 63, 71, 87], [27, 59, 63, 71, 115], [27, 59, 63, 71, 119], [27, 59, 63, 83], [27, 59, 63, 87], [27, 59, 63, 91, 119], [27, 59, 63, 95, 115], [27, 59, 63, 95, 119], [27, 59, 63, 99, 119], [27, 59, 63, 103, 115], [27, 59, 63, 103, 119], [27, 59, 63, 115], [27, 59, 63, 119], [27, 59, 71, 71, 115], [27, 59, 71, 71, 119], [27, 59, 71, 83], [27, 59, 71, 87], [27, 59, 71, 91, 119], [27, 59, 71, 95, 115], [27, 59, 71, 95, 119], [27, 59, 71, 99, 119], [27, 59, 71, 103, 115], [27, 59, 71, 103, 119], [27, 59, 71, 115], [27, 59, 71, 119], [27, 59, 83], [27, 59, 87], [27, 59, 91, 95, 119], [27, 59, 91, 103, 119], [27, 59, 91, 119], [27, 59, 95, 95, 115], [27, 59, 95, 95, 119], [27, 59, 95, 99, 119], [27, 59, 95, 103, 115], [27, 59, 95, 103, 119], [27, 59, 95, 115], [27, 59, 95, 119]]

def lowDim345Lower3333Prefixes2_09 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes2_09Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm2⟩)

private theorem lowDim345Lower3333Prefixes2_09Checked :
    lowDim345Lower3333Prefixes2_09Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm2) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes2_09Valid : ∀ witness ∈ lowDim345Lower3333Prefixes2_09, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm2_perm lowDim345Lower3333Perm2_layers
    lowDim345Lower3333Perm2_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes2_09Checked upper prior)

#print axioms lowDim345Lower3333Prefixes2_09Valid

end FiniteTopology.HighTarget
