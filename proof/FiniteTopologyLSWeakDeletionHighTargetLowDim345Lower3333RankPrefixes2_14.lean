module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes2_14Upper : List Rows := [[59, 59, 71, 71, 87], [59, 59, 71, 71, 115], [59, 59, 71, 71, 119], [59, 59, 71, 83], [59, 59, 71, 87], [59, 59, 71, 91, 119], [59, 59, 71, 95, 115], [59, 59, 71, 95, 119], [59, 59, 71, 115], [59, 59, 71, 119], [59, 59, 83], [59, 59, 87], [59, 59, 91, 95, 119], [59, 59, 91, 103, 119], [59, 59, 91, 119], [59, 59, 95, 95, 115], [59, 59, 95, 95, 119], [59, 59, 95, 99, 119], [59, 59, 95, 103, 115], [59, 59, 95, 103, 119], [59, 59, 95, 115], [59, 59, 95, 119], [59, 59, 115], [59, 59, 119], [59, 63, 63, 71, 83], [59, 63, 63, 71, 87], [59, 63, 63, 71, 115], [59, 63, 63, 71, 119], [59, 63, 63, 83], [59, 63, 63, 87], [59, 63, 63, 91, 115], [59, 63, 63, 91, 119], [59, 63, 63, 95, 115], [59, 63, 63, 95, 119], [59, 63, 63, 115], [59, 63, 63, 119], [59, 63, 71, 71, 83], [59, 63, 71, 71, 87], [59, 63, 71, 71, 115], [59, 63, 71, 71, 119], [59, 63, 71, 83], [59, 63, 71, 87], [59, 63, 71, 91, 115], [59, 63, 71, 91, 119], [59, 63, 71, 95, 115], [59, 63, 71, 95, 119], [59, 63, 71, 115], [59, 63, 71, 119], [59, 63, 83], [59, 63, 87], [59, 63, 91, 91, 119], [59, 63, 91, 95, 115], [59, 63, 91, 95, 119], [59, 63, 91, 99, 119], [59, 63, 91, 103, 115], [59, 63, 91, 103, 119], [59, 63, 91, 115], [59, 63, 91, 119], [59, 63, 95, 95, 115], [59, 63, 95, 95, 119], [59, 63, 95, 99, 115], [59, 63, 95, 99, 119], [59, 63, 95, 103, 115], [59, 63, 95, 103, 119], [59, 63, 95, 115], [59, 63, 95, 119], [59, 63, 115], [59, 63, 119], [59, 71, 71, 83], [59, 71, 71, 87], [59, 71, 71, 91, 115], [59, 71, 71, 91, 119], [59, 71, 71, 95, 115], [59, 71, 71, 95, 119], [59, 71, 71, 115], [59, 71, 71, 119], [59, 71, 83], [59, 71, 87], [59, 71, 91, 91, 119], [59, 71, 91, 95, 115], [59, 71, 91, 95, 119], [59, 71, 91, 99, 119], [59, 71, 91, 103, 115], [59, 71, 91, 103, 119], [59, 71, 91, 115], [59, 71, 91, 119], [59, 71, 95, 95, 115], [59, 71, 95, 95, 119], [59, 71, 95, 99, 115], [59, 71, 95, 99, 119], [59, 71, 95, 103, 115], [59, 71, 95, 103, 119], [59, 71, 95, 115], [59, 71, 95, 119], [59, 71, 115], [59, 71, 119]]

def lowDim345Lower3333Prefixes2_14 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes2_14Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm2⟩)

private theorem lowDim345Lower3333Prefixes2_14Checked :
    lowDim345Lower3333Prefixes2_14Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm2) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes2_14Valid : ∀ witness ∈ lowDim345Lower3333Prefixes2_14, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm2_perm lowDim345Lower3333Perm2_layers
    lowDim345Lower3333Perm2_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes2_14Checked upper prior)

#print axioms lowDim345Lower3333Prefixes2_14Valid

end FiniteTopology.HighTarget
