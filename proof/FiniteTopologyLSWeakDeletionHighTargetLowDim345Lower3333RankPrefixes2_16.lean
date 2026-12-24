module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes2_16Upper : List Rows := [[63, 71, 87], [63, 71, 91, 91, 115], [63, 71, 91, 91, 119], [63, 71, 91, 95, 115], [63, 71, 91, 95, 119], [63, 71, 91, 99, 115], [63, 71, 91, 99, 119], [63, 71, 91, 103, 115], [63, 71, 91, 103, 119], [63, 71, 91, 115], [63, 71, 91, 119], [63, 71, 95, 95, 115], [63, 71, 95, 95, 119], [63, 71, 95, 99, 115], [63, 71, 95, 99, 119], [63, 71, 95, 103, 115], [63, 71, 95, 103, 119], [63, 71, 95, 115], [63, 71, 95, 119], [63, 71, 115], [63, 71, 119], [63, 83], [63, 87], [63, 91, 91, 91, 119], [63, 91, 91, 95, 115], [63, 91, 91, 95, 119], [63, 91, 91, 99, 119], [63, 91, 91, 103, 115], [63, 91, 91, 103, 119], [63, 91, 91, 115], [63, 91, 91, 119], [63, 91, 95, 95, 115], [63, 91, 95, 95, 119], [63, 91, 95, 99, 115], [63, 91, 95, 99, 119], [63, 91, 95, 103, 115], [63, 91, 95, 103, 119], [63, 91, 95, 115], [63, 91, 95, 119], [63, 91, 99, 99, 119], [63, 91, 99, 103, 115], [63, 91, 99, 103, 119], [63, 91, 99, 115], [63, 91, 99, 119], [63, 91, 103, 103, 115], [63, 91, 103, 103, 119], [63, 91, 103, 115], [63, 91, 103, 119], [63, 91, 115], [63, 91, 119], [63, 95, 95, 95, 115], [63, 95, 95, 95, 119], [63, 95, 95, 99, 115], [63, 95, 95, 99, 119], [63, 95, 95, 103, 115], [63, 95, 95, 103, 119], [63, 95, 95, 115], [63, 95, 95, 119], [63, 95, 99, 99, 115], [63, 95, 99, 99, 119], [63, 95, 99, 103, 115], [63, 95, 99, 103, 119], [63, 95, 99, 115], [63, 95, 99, 119], [63, 95, 103, 103, 115], [63, 95, 103, 103, 119], [63, 95, 103, 115], [63, 95, 103, 119], [63, 95, 115], [63, 95, 119], [63, 115], [63, 119], [115], [119]]

def lowDim345Lower3333Prefixes2_16 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes2_16Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm2⟩)

private theorem lowDim345Lower3333Prefixes2_16Checked :
    lowDim345Lower3333Prefixes2_16Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm2) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes2_16Valid : ∀ witness ∈ lowDim345Lower3333Prefixes2_16, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm2_perm lowDim345Lower3333Perm2_layers
    lowDim345Lower3333Perm2_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes2_16Checked upper prior)

#print axioms lowDim345Lower3333Prefixes2_16Valid

end FiniteTopology.HighTarget
