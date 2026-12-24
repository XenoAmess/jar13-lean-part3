module

public import FiniteTopologyLSWeakDeletionCheckedRankPrefixGate

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure

/-- Check only the calculated comparison and length for each prefix in a shared group. -/
def checkRankPrefixComparison (b : Nat) (initial perm upper : Rows) : Bool :=
  decide (upper.length ≤ b) &&
    lexLess (movePrefix (initial ++ upper).length (initial ++ upper) perm) (initial ++ upper)

theorem valid_rankPrefixWitness_of_shared_permutation {k m b : Nat} {initial perm upper : Rows}
    (size : initial.length = k+m)
    (isPerm : perm.Perm (List.range (k+m+b)))
    (layers : ∀ i : Fin (k+m+b), (row perm i < k ↔ i.val < k) ∧
      (k+m ≤ row perm i ↔ k+m ≤ i.val))
    (keeps : ∀ width : Fin (k+m+b+1), k+m ≤ width.val →
      ∀ i : Fin width.val, perm.idxOf i.val < width.val)
    (comparison : checkRankPrefixComparison b initial perm upper = true) :
    (RankPrefixWitness.mk upper perm).validFor k m b initial := by
  have split := Bool.and_eq_true_iff.mp comparison
  have tailBound : upper.length ≤ b := of_decide_eq_true split.1
  have widthEq : (initial ++ upper).length = k+m+upper.length := by simp [size]
  have within : (initial ++ upper).length ≤ k+m+b := by
    rw [widthEq]
    exact Nat.add_le_add_left tailBound _
  have lower : k+m ≤ (initial ++ upper).length := by
    rw [widthEq]
    exact Nat.le_add_right _ _
  exact ⟨within,isPerm,layers,keeps ⟨_,Nat.lt_succ_of_le within⟩ lower,split.2⟩

#print axioms valid_rankPrefixWitness_of_shared_permutation

end FiniteTopology.SortedLayerCatalogue
