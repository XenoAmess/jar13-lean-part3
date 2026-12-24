module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim345Lower3333RankPrefixPermutations

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333Prefixes3_00Upper : List Rows := [[3, 3, 6], [3, 6], [6]]

def lowDim345Lower3333Prefixes3_00 : List RankPrefixWitness :=
    lowDim345Lower3333Prefixes3_00Upper.map (fun upper => ⟨upper,lowDim345Lower3333Perm3⟩)

private theorem lowDim345Lower3333Prefixes3_00Checked :
    lowDim345Lower3333Prefixes3_00Upper.all (checkRankPrefixComparison 5 lowDim345Lower3333 lowDim345Lower3333Perm3) = true := by
  decide +kernel

theorem lowDim345Lower3333Prefixes3_00Valid : ∀ witness ∈ lowDim345Lower3333Prefixes3_00, witness.validFor 3 4 5 lowDim345Lower3333 := by
  intro witness present
  obtain ⟨upper,prior,rfl⟩ := List.mem_map.mp present
  exact valid_rankPrefixWitness_of_shared_permutation rfl lowDim345Lower3333Perm3_perm lowDim345Lower3333Perm3_layers
    lowDim345Lower3333Perm3_prefix (List.all_eq_true.mp lowDim345Lower3333Prefixes3_00Checked upper prior)

#print axioms lowDim345Lower3333Prefixes3_00Valid

end FiniteTopology.HighTarget
