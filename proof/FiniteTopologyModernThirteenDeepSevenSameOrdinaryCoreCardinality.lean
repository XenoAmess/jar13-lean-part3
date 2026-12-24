module

public import FiniteTopologyModernThirteenDeepSevenSameOrdinaryBeatDepth
public import FiniteTopologyBeatReduction

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

open Topology ContinuousMap

universe u

set_option linter.style.haveILetI false

/-- A beat-free finite core injects into every homotopy-equivalent finite order. -/
theorem beat_free_card_le_of_homotopy {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    [Finite P] [Finite Q] (clean : NoBeat P) (e : WithUpperSet P ≃ₕ WithUpperSet Q) :
    Nat.card P ≤ Nat.card Q := by
  letI : PartialOrder (WithUpperSet P) := inferInstanceAs (PartialOrder P)
  letI : Finite (WithUpperSet P) := inferInstanceAs (Finite P)
  have clean' : NoBeat (WithUpperSet P) := clean
  have id := eq_id_of_homotopic_id clean' (e.invFun.comp e.toFun) e.left_inv.symm
  have safe : Function.Injective e.toFun := by
    intro x y equal
    have next := congrArg e.invFun equal
    have inverse (p : WithUpperSet P) : e.invFun (e.toFun p) = p :=
      congrArg (fun map : C(WithUpperSet P, WithUpperSet P) => map p) id
    exact (inverse x).symm.trans (next.trans (inverse y))
  exact Nat.card_le_card_of_injective (WithUpperSet.ofUpperSet ∘ e.toFun ∘ WithUpperSet.toUpperSet)
    (WithUpperSet.ofUpperSet.injective.comp (safe.comp WithUpperSet.toUpperSet.injective))

theorem OrdinaryBeatDepth.produces_homotopy {P : Type u} [PartialOrder P] [Finite P] {depth : Nat}
    (ready : OrdinaryBeatDepth depth P) :
    ∃ (Q : Type u) (_ : PartialOrder Q) (_ : Finite Q),
      Nat.card Q + depth = Nat.card P ∧ Nonempty (WithUpperSet P ≃ₕ WithUpperSet Q) := by
  induction depth generalizing P with
  | zero => exact ⟨P, inferInstance, inferInstance, Nat.add_zero _, ⟨HomotopyEquiv.refl _⟩⟩
  | succ depth ih =>
    obtain ⟨x,beat,tail⟩ := ready
    let S := {y : P // y ≠ x}
    obtain ⟨T,order,finite,count,⟨remaining⟩⟩ := ih tail
    letI : PartialOrder T := order
    letI : Finite T := finite
    have drops := deleteNatCard_add_one x
    obtain ⟨move⟩ := beatDeletion_homotopyEquiv beat
    exact ⟨T,order,finite,by omega,⟨move.trans remaining⟩⟩

theorem OrdinaryBeatDepth.bound_by_core {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    [Finite P] [Finite Q] {depth : Nat} (ready : OrdinaryBeatDepth depth P)
    (clean : NoBeat Q) (equivalence : WithUpperSet P ≃ₕ WithUpperSet Q) :
    Nat.card Q + depth ≤ Nat.card P := by
  obtain ⟨T,order,finite,size,⟨provided⟩⟩ := ready.produces_homotopy
  letI : PartialOrder T := order
  letI : Finite T := finite
  have noFewer := beat_free_card_le_of_homotopy clean (equivalence.symm.trans provided)
  omega

theorem equivalent_ordinary_cores_card_eq {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    [Finite P] [Finite Q] (left : NoBeat P) (right : NoBeat Q)
    (equivalence : WithUpperSet P ≃ₕ WithUpperSet Q) :
    Nat.card P = Nat.card Q :=
  Nat.le_antisymm (beat_free_card_le_of_homotopy left equivalence)
    (beat_free_card_le_of_homotopy right equivalence.symm)

#print axioms beat_free_card_le_of_homotopy
#print axioms OrdinaryBeatDepth.produces_homotopy
#print axioms OrdinaryBeatDepth.bound_by_core
#print axioms equivalent_ordinary_cores_card_eq

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame
