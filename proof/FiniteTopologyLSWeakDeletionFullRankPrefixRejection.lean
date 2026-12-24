module

public import FiniteTopologyLSWeakDeletionFullRankRelabelMinimum
public import Batteries.Tactic.OpenPrivate
import all FiniteTopologyLSWeakDeletionCanonicalSortedLayers

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure
open private lt_append_of_same_length from FiniteTopologyLSWeakDeletionCanonicalSortedLayers

universe u

theorem movePrefix_take {n width : Nat} {rows perm : Rows}
    (bounded : width ≤ n)
    (keepsPrefix : ∀ i : Fin width, perm.idxOf i.val < width) :
    (movePrefix n rows perm).take width = movePrefix width (rows.take width) perm := by
  apply List.ext_getElem
  · simp [movePrefix,Nat.min_eq_left bounded]
  · intro i onLeft onRight
    have within : i < width := by simpa [movePrefix] using onRight
    have same : row (rows.take width) (perm.idxOf i) = row rows (perm.idxOf i) := by
      unfold row
      rw [List.getElem?_take_of_lt (keepsPrefix ⟨i,within⟩)]
    simp only [List.getElem_take,movePrefix,List.getElem_map,List.getElem_range,same]

/-- The first strict difference rejects every completion of a decreasing prefix. -/
theorem moved_full_rank_lt_of_prefix {n width : Nat} {below perm head : Rows}
    (bounded : width ≤ n) (length : below.length = n)
    (keepsPrefix : ∀ i : Fin width, perm.idxOf i.val < width)
    (samePrefix : below.take width = head)
    (drops : lexLess (movePrefix width head perm) head = true) :
    lexLess (movePrefix n below perm) below = true := by
  have moves := movePrefix_take (rows := below) (perm := perm) bounded keepsPrefix
  have comparison : (movePrefix n below perm).take width < below.take width := by
    rw [moves,samePrefix]
    exact (lexLess_iff_lt _ _).mp drops
  have exactLength : ((movePrefix n below perm).take width).length = (below.take width).length := by
    simp [movePrefix,length]
  have full := lt_append_of_same_length exactLength comparison
    ((movePrefix n below perm).drop width) (below.drop width)
  rw [List.take_append_drop,List.take_append_drop] at full
  exact (lexLess_iff_lt _ _).mpr full

#print axioms movePrefix_take
#print axioms moved_full_rank_lt_of_prefix

end FiniteTopology.SortedLayerCatalogue
