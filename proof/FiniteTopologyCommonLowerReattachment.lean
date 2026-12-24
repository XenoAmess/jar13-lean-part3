module

public import FiniteTopologyMaximalIdealCrossing
public import FiniteTopologyLSWeakDeletionHighTargetCommonContractible
import FiniteTopologyLSMarkedThirteenElevenOutsiderNoncontractible
import FiniteTopologySmallLSConnected

@[expose] public section

namespace FiniteTopology.MaximalLowerHull
open Topology
universe u
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {P : Type u} [PartialOrder P] [Finite P]

/-- Restore a weak point in a finite order of at most eight points.
The realized space is contractible by reattachment and the eight-point
theorem upgrades it to a finite-space contraction. -/
theorem small_restore {x : P} (size : Nat.card P ≤ 8) (weak : IsWeakPoint x)
    (cut : ContractibleSpace (WithLowerSet {z : P // z ≠ x})) :
    ContractibleSpace (WithLowerSet P) := by
  classical
  let : Fintype P := Fintype.ofFinite P
  have weakDel := weaklyContractible_of_contractibleSpace
    ((contractible_upperSet_iff_lowerSet _).mpr cut)
  have realized := orderRealization_reattach_weak_point x weak
    (orderRealization_contractible_of_weakly_contractible weakDel.1 weakDel.2)
  exact contractible_lower_of_weak_category_one_small P size
    (ordinary_category_one_of_contractible realized)

/-- Restore a point below both selected peaks. Only their common
lower order is subject to a cardinality bound. -/
theorem common_restore {a b x : P} (xa : x < a) (xb : x < b)
    (lower : ContractibleSpace (WithUpperSet {z : P // z < x}))
    (size : Nat.card (Common a b) ≤ 8)
    (cut : ContractibleSpace (WithLowerSet {p : {z : P // z ≠ x} // p.val ≤ a ∧ p.val ≤ b})) :
    ContractibleSpace (WithLowerSet (Common a b)) := by
  let mark : Common a b := ⟨x,xa.le,xb.le⟩
  let cutIso : {p : Common a b // p ≠ mark} ≃o
      {p : {z : P // z ≠ x} // p.val ≤ a ∧ p.val ≤ b} :=
    ⟨⟨fun p => ⟨⟨p.val.val,fun h => p.property (Subtype.ext h)⟩,p.val.property⟩,
      fun p => ⟨⟨p.val.val,p.property⟩,fun h => p.val.property (congrArg Subtype.val h)⟩,
      fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩
  let linkIso : {p : Common a b // p < mark} ≃o {p : P // p < x} :=
    ⟨⟨fun p => ⟨p.val.val,p.property⟩,
      fun p => ⟨⟨p.val,(p.property.trans xa).le,(p.property.trans xb).le⟩,p.property⟩,
      fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩
  have weak : IsWeakPoint mark :=
    Or.inl ((upperSetHomeomorph linkIso).contractibleSpace_iff.mpr lower)
  exact small_restore size weak ((lowerSetHomeomorph cutIso).contractibleSpace_iff.mpr cut)

#print axioms small_restore
#print axioms common_restore
end FiniteTopology.MaximalLowerHull
