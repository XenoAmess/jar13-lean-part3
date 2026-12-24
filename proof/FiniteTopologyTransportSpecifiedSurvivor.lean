module

public import FiniteTopologyR865FirstRiseCoreSemantic
public import FiniteTopologyHomeomorphism
public import FiniteTopology

@[expose] public section

namespace FiniteTopology.SpecifiedSurvivor

open Topology ContinuousMap
universe u
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-- Rigidity turns a homotopy inverse into a genuine left inverse on a core. -/
theorem rigid_left [Finite P] (clean : NoBeat P)
    (e : WithUpperSet P ≃ₕ WithUpperSet Q) : Function.LeftInverse e.invFun e.toFun := by
  let order : PartialOrder (WithUpperSet P) := ‹PartialOrder P›
  let : Finite (WithUpperSet P) := Finite.of_equiv P WithUpperSet.toUpperSet
  have free : @NoBeat (WithUpperSet P) order := fun z => clean (WithUpperSet.ofUpperSet z)
  have h := @eq_id_of_homotopic_id (WithUpperSet P) order inferInstance inferInstance
    inferInstance free (e.invFun.comp e.toFun) e.left_inv.symm
  intro x
  exact congrArg (fun f : C(WithUpperSet P, WithUpperSet P) => f x) h

theorem core_order_iso [Finite P] [Finite Q] (left : NoBeat P) (right : NoBeat Q)
    (e : WithLowerSet P ≃ₕ WithLowerSet Q) : Nonempty (P ≃o Q) := by
  let a : WithUpperSet Pᵒᵈ ≃ₜ WithLowerSet P := WithUpperSet.toDualHomeomorph (α := Pᵒᵈ)
  let b : WithUpperSet Qᵒᵈ ≃ₜ WithLowerSet Q := WithUpperSet.toDualHomeomorph (α := Qᵒᵈ)
  let h := a.toHomotopyEquiv.trans (e.trans b.symm.toHomotopyEquiv)
  have p : NoBeat Pᵒᵈ := fun z => ⟨(left (OrderDual.ofDual z)).2, (left (OrderDual.ofDual z)).1⟩
  have q : NoBeat Qᵒᵈ := fun z => ⟨(right (OrderDual.ofDual z)).2, (right (OrderDual.ofDual z)).1⟩
  let f : WithUpperSet Pᵒᵈ ≃ₜ WithUpperSet Qᵒᵈ :=
    { toFun := h.toFun
      invFun := h.invFun
      left_inv := rigid_left p h
      right_inv := rigid_left q h.symm
      continuous_toFun := h.toFun.continuous
      continuous_invFun := h.invFun.continuous }
  exact ⟨(orderIsoOfUpperSetHomeomorph f).dual⟩

theorem path_homotopy [Fintype P] [DecidableEq P]
    {s : Finset P} (path : BeatDeletionPath Finset.univ s) :
    Nonempty (WithLowerSet P ≃ₕ WithLowerSet s) := by
  let e : P ≃o (Finset.univ : Finset P) :=
    { toFun := fun z => ⟨z, Finset.mem_univ z⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  obtain ⟨h⟩ := path.lowerSubdivisionHomotopyEquiv 0
  exact ⟨(lowerSetHomeomorph e).toHomotopyEquiv.trans h⟩

/-- Neither the path in the first order nor the path in the second
order has to agree with the particular sequence chosen by an algorithm. -/
theorem transport_core [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {s : Finset P} {t : Finset Q}
    (source : BeatDeletionPath Finset.univ s) (target : BeatDeletionPath Finset.univ t)
    (left : NoBeat s) (right : NoBeat t) (e : WithLowerSet P ≃ₕ WithLowerSet Q) :
    Nonempty (s ≃o t) := by
  obtain ⟨a⟩ := path_homotopy source
  obtain ⟨b⟩ := path_homotopy target
  exact core_order_iso left right (a.symm.trans (e.trans b))

#print axioms rigid_left
#print axioms core_order_iso
#print axioms path_homotopy
#print axioms transport_core
end FiniteTopology.SpecifiedSurvivor
