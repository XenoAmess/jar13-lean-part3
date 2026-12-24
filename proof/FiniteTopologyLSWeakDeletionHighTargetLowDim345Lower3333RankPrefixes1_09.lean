module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes1_09Upper : List Rows := [[63, 71, 75, 107], [63, 71, 75, 111], [63, 71, 79, 99], [63, 71, 79, 103], [63, 71, 79, 107], [63, 71, 79, 111], [63, 71, 99], [63, 71, 103], [63, 71, 107], [63, 71, 111], [63, 75, 75, 99], [63, 75, 75, 103], [63, 75, 75, 107], [63, 75, 75, 111], [63, 75, 79, 99], [63, 75, 79, 103], [63, 75, 79, 107], [63, 75, 79, 111], [63, 75, 99], [63, 75, 103], [63, 75, 107], [63, 75, 111], [63, 79, 79, 99], [63, 79, 79, 103], [63, 79, 79, 107], [63, 79, 79, 111], [63, 79, 99], [63, 79, 103], [63, 79, 107], [63, 79, 111], [63, 99], [63, 103], [63, 107], [63, 111], [99], [103], [107], [111]]

def lowDim345Lower3333Prefixes1_09 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes1_09Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm1⟩)

private theorem lowDim345Lower3333Prefixes1_09Checked :
    lowDim345Lower3333Prefixes1_09Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm1) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes1_09Valid : ∀ witness ∈ lowDim345Lower3333Prefixes1_09, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm1_perm lowDim345Lower3333Perm1_layers
    lowDim345Lower3333Perm1_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes1_09Checked upper prior)

#print axioms lowDim345Lower3333Prefixes1_09Valid

end FiniteTopology.HighTarget
