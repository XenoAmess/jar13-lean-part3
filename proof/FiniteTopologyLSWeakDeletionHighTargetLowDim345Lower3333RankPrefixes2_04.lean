module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes2_04Upper : List Rows := [[5, 31, 59, 91, 119], [5, 31, 59, 95, 115], [5, 31, 59, 95, 119], [5, 31, 59, 99, 115], [5, 31, 59, 99, 119], [5, 31, 59, 103, 115], [5, 31, 59, 103, 119], [5, 31, 59, 115], [5, 31, 59, 119], [5, 31, 63, 71, 115], [5, 31, 63, 71, 119], [5, 31, 63, 83], [5, 31, 63, 87], [5, 31, 63, 91, 115], [5, 31, 63, 91, 119], [5, 31, 63, 95, 115], [5, 31, 63, 95, 119], [5, 31, 63, 99, 115], [5, 31, 63, 99, 119], [5, 31, 63, 103, 115], [5, 31, 63, 103, 119], [5, 31, 63, 115], [5, 31, 63, 119], [5, 31, 99, 115], [5, 31, 99, 119], [5, 31, 103, 115], [5, 31, 103, 119], [5, 31, 115], [5, 31, 119], [5, 51], [5, 55], [5, 59, 59, 71, 83], [5, 59, 59, 71, 87], [5, 59, 59, 71, 115], [5, 59, 59, 71, 119], [5, 59, 59, 83], [5, 59, 59, 87], [5, 59, 59, 91, 119], [5, 59, 59, 95, 115], [5, 59, 59, 95, 119], [5, 59, 59, 115], [5, 59, 59, 119], [5, 59, 63, 71, 83], [5, 59, 63, 71, 87], [5, 59, 63, 71, 115], [5, 59, 63, 71, 119], [5, 59, 63, 83], [5, 59, 63, 87], [5, 59, 63, 91, 115], [5, 59, 63, 91, 119], [5, 59, 63, 95, 115], [5, 59, 63, 95, 119], [5, 59, 63, 115], [5, 59, 63, 119], [5, 59, 71, 83], [5, 59, 71, 87], [5, 59, 71, 91, 115], [5, 59, 71, 91, 119], [5, 59, 71, 95, 115], [5, 59, 71, 95, 119], [5, 59, 71, 115], [5, 59, 71, 119], [5, 59, 83], [5, 59, 87], [5, 59, 91, 91, 119], [5, 59, 91, 95, 115], [5, 59, 91, 95, 119], [5, 59, 91, 99, 119], [5, 59, 91, 103, 115], [5, 59, 91, 103, 119], [5, 59, 91, 115], [5, 59, 91, 119], [5, 59, 95, 95, 115], [5, 59, 95, 95, 119], [5, 59, 95, 99, 115], [5, 59, 95, 99, 119], [5, 59, 95, 103, 115], [5, 59, 95, 103, 119], [5, 59, 95, 115], [5, 59, 95, 119], [5, 59, 115], [5, 59, 119], [5, 63, 63, 71, 83], [5, 63, 63, 71, 87], [5, 63, 63, 71, 115], [5, 63, 63, 71, 119], [5, 63, 63, 83], [5, 63, 63, 87], [5, 63, 63, 91, 115], [5, 63, 63, 91, 119], [5, 63, 63, 95, 115], [5, 63, 63, 95, 119], [5, 63, 63, 115], [5, 63, 63, 119], [5, 63, 71, 83], [5, 63, 71, 87]]

def lowDim345Lower3333Prefixes2_04 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes2_04Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm2⟩)

private theorem lowDim345Lower3333Prefixes2_04Checked :
    lowDim345Lower3333Prefixes2_04Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm2) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes2_04Valid : ∀ witness ∈ lowDim345Lower3333Prefixes2_04, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm2_perm lowDim345Lower3333Perm2_layers
    lowDim345Lower3333Perm2_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes2_04Checked upper prior)

#print axioms lowDim345Lower3333Prefixes2_04Valid

end FiniteTopology.HighTarget
