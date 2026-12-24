module

public import FiniteTopologyDeepEightFastAppendMasks
public import FiniteTopologyWeakAcyclic

@[expose] public section

namespace FiniteTopology.DeepEightScreen

open Topology WeakDeletionMaskedBeat

private theorem not_contractible_of_isolate {P : Type*} [PartialOrder P]
    (p q : P) (different : p ≠ q) (isolated : ∀ x : P, ¬ (p < x ∨ x < p)) :
    ¬ ContractibleSpace (WithUpperSet P) := by
  intro contractible
  letI : ContractibleSpace (WithUpperSet P) := contractible
  letI : PartialOrder (WithUpperSet P) := inferInstanceAs (PartialOrder P)
  let x := WithUpperSet.toUpperSet p
  let y := WithUpperSet.toUpperSet q
  have stationary (z : WithUpperSet P)
      (path : Relation.ReflTransGen (fun a b : WithUpperSet P => a < b ∨ b < a) x z) : z = x := by
    induction path with
    | refl => rfl
    | tail _ edge prior =>
      rw [prior] at edge
      exact (isolated _ edge).elim
  have equated := stationary y (comparison_walk_of_preconnected x y)
  exact different (WithUpperSet.toUpperSet.injective equated.symm)

/-- A vertex without incident comparisons and a distinct surviving
vertex rule out contractibility of an induced strict neighborhood. -/
def isolatedPairCheck {n : Nat} (r : Rows) (live : Nat) (p q : Fin n) : Bool :=
  ((p != q) && live.testBit p && live.testBit q) &&
    (((extensionAbove n r p ||| extensionBelow n r p) &&& live) == 0)

theorem isolated_pair_blocks_masked_contraction {n : Nat} {r : Rows}
    (order : StrictOrder n r) (live : Nat) (p q : Fin n)
    (checked : isolatedPairCheck r live p q = true) :
    maskedGreedy (upperMasks n r) (lowerMasks n r) n live = false := by
  classical
  rw [maskedGreedy_eq]
  apply Bool.eq_false_iff.mpr
  intro contradicts
  let labels := activePoints n live
  let P := ActiveVertices n labels
  let po := activeOrder order labels
  letI : PartialOrder P := po
  have unique : labels.Nodup := List.nodup_range.filter _
  have bounded : ∀ i ∈ labels, i < n := fun _ h => (mem_activePoints.mp h).1
  have room : labels.length ≤ n + 1 := by
    have bound := List.length_filter_le live.testBit (List.range n)
    simp only [List.length_range] at bound
    exact bound.trans (Nat.le_succ n)
  have existsContraction := (greedyBeatContraction_iff order unique bounded room).mp contradicts
  simp only [isolatedPairCheck, Bool.and_eq_true_iff] at checked
  obtain ⟨⟨⟨different, pIn⟩, qIn⟩, noNeighbors⟩ := checked
  let x : P := ⟨p, mem_activePoints.mpr ⟨p.isLt,pIn⟩⟩
  let y : P := ⟨q, mem_activePoints.mpr ⟨q.isLt,qIn⟩⟩
  have separated : x ≠ y := fun same => bne_iff_ne.mp different (congrArg Subtype.val same)
  have alone (z : P) : ¬ (po.lt x z ∨ po.lt z x) := by
    have noBits := congrArg (fun m : Nat => m.testBit z.val.val) (beq_iff_eq.mp noNeighbors)
    have liveZ := (mem_activePoints.mp z.property).2
    simp only [Nat.testBit_and, Nat.testBit_or, testBit_extensionAbove, testBit_extensionBelow,
      liveZ, Bool.and_true, Nat.zero_testBit] at noBits
    change ¬ (strict r p z.val = true ∨ strict r z.val p = true)
    intro edge
    exact Bool.false_ne_true (noBits.symm.trans (Bool.or_eq_true_iff.mpr edge))
  exact @not_contractible_of_isolate P po x y separated alone existsContraction

#print axioms isolated_pair_blocks_masked_contraction

end FiniteTopology.DeepEightScreen
