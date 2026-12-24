module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes0_00Upper : List Rows := [[3, 3, 71], [3, 3, 75], [3, 3, 79], [3, 3, 83], [3, 3, 87], [3, 3, 91], [3, 3, 95], [3, 5, 71], [3, 5, 75], [3, 5, 79], [3, 5, 83], [3, 5, 87], [3, 5, 91], [3, 5, 95], [3, 7, 71], [3, 7, 75], [3, 7, 79], [3, 7, 83], [3, 7, 87], [3, 7, 91], [3, 7, 95], [3, 15, 71], [3, 15, 75], [3, 15, 79], [3, 15, 83], [3, 15, 87], [3, 15, 91], [3, 15, 95], [3, 27, 71], [3, 27, 75], [3, 27, 79], [3, 27, 83], [3, 27, 87], [3, 27, 91], [3, 27, 95], [3, 31, 71], [3, 31, 75], [3, 31, 79], [3, 31, 83], [3, 31, 87], [3, 31, 91], [3, 31, 95], [3, 71], [3, 75], [3, 79], [3, 83], [3, 87], [3, 91], [3, 95], [5, 5, 71], [5, 5, 75], [5, 5, 79], [5, 5, 83], [5, 5, 87], [5, 5, 91], [5, 5, 95], [5, 6, 71], [5, 6, 75], [5, 6, 79], [5, 6, 83], [5, 6, 87], [5, 6, 91], [5, 6, 95], [5, 7, 71], [5, 7, 75], [5, 7, 79], [5, 7, 83], [5, 7, 87], [5, 7, 91], [5, 7, 95], [5, 15, 71], [5, 15, 75], [5, 15, 79], [5, 15, 83], [5, 15, 87], [5, 15, 91], [5, 15, 95], [5, 27, 71], [5, 27, 75], [5, 27, 79], [5, 27, 83], [5, 27, 87], [5, 27, 91], [5, 27, 95], [5, 31, 71], [5, 31, 75], [5, 31, 79], [5, 31, 83], [5, 31, 87], [5, 31, 91], [5, 31, 95], [5, 71], [5, 75], [5, 79], [5, 83], [5, 87]]

def lowDim345Lower3333Prefixes0_00 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes0_00Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm0⟩)

private theorem lowDim345Lower3333Prefixes0_00Checked :
    lowDim345Lower3333Prefixes0_00Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm0) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes0_00Valid : ∀ witness ∈ lowDim345Lower3333Prefixes0_00, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm0_perm lowDim345Lower3333Perm0_layers
    lowDim345Lower3333Perm0_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes0_00Checked upper prior)

#print axioms lowDim345Lower3333Prefixes0_00Valid

end FiniteTopology.HighTarget
