module

public import FiniteTopologyTransportSpecifiedSurvivor
public import FiniteTopologyMarkedAtlasPredecessor

@[expose] public section

namespace FiniteTopology
open Topology ContinuousMap
universe u

theorem MarkedOrder.Reduction.complement_homotopy {M N : MarkedOrder.{u}}
    (path : MarkedOrder.Reduction M N) : Finite M.Point →
    Nonempty (WithLowerSet {z : M.Point // z ≠ M.mark} ≃ₕ
      WithLowerSet {z : N.Point // z ≠ N.mark}) := by
  induction path with
  | done M => exact fun _ => ⟨HomotopyEquiv.refl _⟩
  | step M N y d survives distinct beat tail ih =>
    intro finiteM
    let R := {z : M.Point // z ≠ M.mark}
    let Q := {z : M.Point // z ≠ y}
    let cut : R := ⟨y, survives.symm⟩
    let mark : Q := ⟨M.mark, survives⟩
    let swap : {z : R // z ≠ cut} ≃o {z : Q // z ≠ mark} :=
      eraseDistinctOrderIso M.mark y survives
    have h := (beat.restrict (S := fun z => z ≠ M.mark) survives.symm distinct).isBeat
    obtain ⟨first⟩ := beatDeletion_lowerSubdivision_homotopyEquiv h 0
    obtain ⟨rest⟩ := ih (inferInstanceAs (Finite Q))
    exact ⟨first.trans ((lowerSetHomeomorph swap).toHomotopyEquiv.trans rest)⟩

namespace SpecifiedSurvivor
open MarkedOrder

/-- The survivor may be chosen before reducing the marked source.
There is no size, connectivity or category restriction in this transfer. -/
theorem rigid_representative {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P]
    {x : P} {v w a b i j k l : Nat}
    (weak : IsWeakPoint x)
    (before : OrderCategoryDepthAt P v k a i)
    (after : OrderCategoryDepthAt {z : P // z ≠ x} w l b j)
    {s : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ s)
    (free : NoBeat s) :
    ∃ N : MarkedOrder.{u}, ∃ nf : Fintype N.Point, ∃ nd : DecidableEq N.Point,
      letI := nf
      letI := nd
      Nat.card N.Point ≤ Nat.card P ∧ IsWeakPoint N.mark ∧
      (∀ y d : N.Point, N.mark ≠ y → BeatDominatedBy y d → d = N.mark) ∧
      OrderCategoryDepthAt N.Point v k a i ∧
      OrderCategoryDepthAt {z : N.Point // z ≠ N.mark} w l b j ∧
      ∃ t : Finset {z : N.Point // z ≠ N.mark}, BeatDeletionPath Finset.univ t ∧
        NoBeat t ∧ Nonempty (s ≃o t) := by
  classical
  let M : MarkedOrder.{u} := ⟨P, inferInstance, x⟩
  have fin : Finite M.Point := inferInstanceAs (Finite P)
  have profiles : WeakDeletionProfiles M v k a i w l b j :=
    ⟨inferInstanceAs (Fintype P), inferInstanceAs (DecidableEq P), weak, before, after⟩
  obtain ⟨N, hn, irreducible, reduce⟩ := exists_reduction_to_core M
  let : Fintype N.Point := Fintype.ofFinite _
  have reduced := (reduce.weakDeletionProfiles_iff v k a i w l b j fin).mp profiles
  obtain ⟨weakN, beforeN, afterN⟩ := reduced.holds
  obtain ⟨h⟩ := reduce.complement_homotopy fin
  obtain ⟨t, clean, survivor⟩ := exists_beatCorePath
    (Finset.univ : Finset {z : N.Point // z ≠ N.mark})
  refine ⟨N, inferInstance, inferInstance, reduce.card_le fin, weakN, ?_, beforeN, afterN,
    t, survivor, clean, transport_core path survivor free clean h⟩
  intro y d hy beat
  exact Classical.byContradiction fun hd =>
    (noSameColorBeat_mark_iff N.mark).mp irreducible y d hy.symm hd beat

end SpecifiedSurvivor
#print axioms MarkedOrder.Reduction.complement_homotopy
#print axioms SpecifiedSurvivor.rigid_representative
end FiniteTopology
