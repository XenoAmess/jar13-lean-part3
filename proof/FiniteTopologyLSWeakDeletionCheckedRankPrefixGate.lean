module

public import FiniteTopologyLSWeakDeletionFullRankPrefixRejection
public import FiniteTopologyLSWeakDeletionWholeRankMinimum

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure

universe u

/-- A proposed upper prefix and a layer permutation decreasing the full rank list. -/
structure RankPrefixWitness where
  upper : Rows
  permutation : Rows

def RankPrefixWitness.validFor (k m b : Nat) (initial : Rows) (witness : RankPrefixWitness) : Prop :=
  let head := initial ++ witness.upper
  head.length ≤ k+m+b ∧
  witness.permutation.Perm (List.range (k+m+b)) ∧
  (∀ i : Fin (k+m+b), (row witness.permutation i < k ↔ i.val < k) ∧
    (k+m ≤ row witness.permutation i ↔ k+m ≤ i.val)) ∧
  (∀ i : Fin head.length, witness.permutation.idxOf i.val < head.length) ∧
  lexLess (movePrefix head.length head witness.permutation) head = true

def rankPrefixRejects (witnesses : List RankPrefixWitness) (upper : Rows) : Bool :=
  witnesses.any (fun witness => upper.take witness.upper.length == witness.upper)

/-- A list of checked prefixes is safe to omit when using a full minimum-rank encoding. -/
theorem rankPrefixRejects_eq_false_of_least {C : Type u} [PartialOrder C] {k m b : Nat}
    {labels : C ≃ Fin (k+m+b)}
    (valid : RespectsLayers (k:=k) (m:=m) (b:=b) labels)
    (least : ∀ other : C ≃ Fin (k+m+b), RespectsLayers (k:=k) (m:=m) (b:=b) other →
      rankList labels ≤ rankList other)
    {witnesses : List RankPrefixWitness}
    (checked : ∀ witness ∈ witnesses, witness.validFor k m b ((rankList labels).take (k+m))) :
    rankPrefixRejects witnesses ((rankList labels).drop (k+m)) = false := by
  apply Bool.eq_false_iff.mpr
  intro rejected
  obtain ⟨witness, member, matchHead⟩ := List.any_eq_true.mp rejected
  have agrees : ((rankList labels).drop (k+m)).take witness.upper.length = witness.upper :=
    beq_iff_eq.mp matchHead
  have rest := List.take_append_drop witness.upper.length ((rankList labels).drop (k+m))
  rw [agrees] at rest
  have split : rankList labels =
      ((rankList labels).take (k+m) ++ witness.upper) ++
        ((rankList labels).drop (k+m)).drop witness.upper.length := by
    refine (List.take_append_drop (k+m) (rankList labels)).symm.trans ?_
    rw [List.append_assoc,rest]
  have prefixEq : (rankList labels).take
      (((rankList labels).take (k+m) ++ witness.upper).length) =
      (rankList labels).take (k+m) ++ witness.upper := by
    refine (congrArg (List.take (((rankList labels).take (k+m) ++ witness.upper).length))
      split).trans ?_
    exact List.take_left
  obtain ⟨bounded,perm,keepsLayers,keepsPrefix,drops⟩ := checked witness member
  have rejected := moved_full_rank_lt_of_prefix bounded (by simp [rankList]) keepsPrefix prefixEq drops
  rw [moved_rank_not_less_of_least valid least perm keepsLayers] at rejected
  contradiction

#print axioms rankPrefixRejects_eq_false_of_least

end FiniteTopology.SortedLayerCatalogue
