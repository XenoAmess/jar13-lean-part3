module

public import FiniteTopologyLSWeakDeletionRankPrefixWitnessGroups

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345Lower3333 : Rows := [0, 0, 0, 3, 3, 3, 3]

def lowDim345Lower3333Perm0 : Rows := [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]

theorem lowDim345Lower3333Perm0_perm : lowDim345Lower3333Perm0.Perm (List.range 12) := by decide +kernel
theorem lowDim345Lower3333Perm0_layers : ∀ i : Fin 12, (row lowDim345Lower3333Perm0 i < 3 ↔ i.val < 3) ∧
    (7 ≤ row lowDim345Lower3333Perm0 i ↔ 7 ≤ i.val) := by decide +kernel
theorem lowDim345Lower3333Perm0_prefix : ∀ width : Fin 13, 7 ≤ width.val →
    ∀ i : Fin width.val, lowDim345Lower3333Perm0.idxOf i.val < width.val := by decide +kernel

#print axioms lowDim345Lower3333Perm0_perm
#print axioms lowDim345Lower3333Perm0_layers
#print axioms lowDim345Lower3333Perm0_prefix

def lowDim345Lower3333Perm1 : Rows := [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]

theorem lowDim345Lower3333Perm1_perm : lowDim345Lower3333Perm1.Perm (List.range 12) := by decide +kernel
theorem lowDim345Lower3333Perm1_layers : ∀ i : Fin 12, (row lowDim345Lower3333Perm1 i < 3 ↔ i.val < 3) ∧
    (7 ≤ row lowDim345Lower3333Perm1 i ↔ 7 ≤ i.val) := by decide +kernel
theorem lowDim345Lower3333Perm1_prefix : ∀ width : Fin 13, 7 ≤ width.val →
    ∀ i : Fin width.val, lowDim345Lower3333Perm1.idxOf i.val < width.val := by decide +kernel

#print axioms lowDim345Lower3333Perm1_perm
#print axioms lowDim345Lower3333Perm1_layers
#print axioms lowDim345Lower3333Perm1_prefix

def lowDim345Lower3333Perm2 : Rows := [0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]

theorem lowDim345Lower3333Perm2_perm : lowDim345Lower3333Perm2.Perm (List.range 12) := by decide +kernel
theorem lowDim345Lower3333Perm2_layers : ∀ i : Fin 12, (row lowDim345Lower3333Perm2 i < 3 ↔ i.val < 3) ∧
    (7 ≤ row lowDim345Lower3333Perm2 i ↔ 7 ≤ i.val) := by decide +kernel
theorem lowDim345Lower3333Perm2_prefix : ∀ width : Fin 13, 7 ≤ width.val →
    ∀ i : Fin width.val, lowDim345Lower3333Perm2.idxOf i.val < width.val := by decide +kernel

#print axioms lowDim345Lower3333Perm2_perm
#print axioms lowDim345Lower3333Perm2_layers
#print axioms lowDim345Lower3333Perm2_prefix

def lowDim345Lower3333Perm3 : Rows := [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

theorem lowDim345Lower3333Perm3_perm : lowDim345Lower3333Perm3.Perm (List.range 12) := by decide +kernel
theorem lowDim345Lower3333Perm3_layers : ∀ i : Fin 12, (row lowDim345Lower3333Perm3 i < 3 ↔ i.val < 3) ∧
    (7 ≤ row lowDim345Lower3333Perm3 i ↔ 7 ≤ i.val) := by decide +kernel
theorem lowDim345Lower3333Perm3_prefix : ∀ width : Fin 13, 7 ≤ width.val →
    ∀ i : Fin width.val, lowDim345Lower3333Perm3.idxOf i.val < width.val := by decide +kernel

#print axioms lowDim345Lower3333Perm3_perm
#print axioms lowDim345Lower3333Perm3_layers
#print axioms lowDim345Lower3333Perm3_prefix

end FiniteTopology.HighTarget
