module

public import FiniteTopologyLSSixNoncontractibleLink
public import FiniteTopologyLSMarkedThirteenDualOneOutsiderModernGeometry
public import FiniteTopologyLSMarkedThirteenDualPathModernAtlasSupport

@[expose] public section

/-! Exact finite geometric domains for the singleton-outsider branches
with one five-point contractible strict link. -/

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology ThirteenDualOneOutsider ThirteenDualPath

private theorem noncontractible_lower {P : Type} [PartialOrder P] [Finite P] {x : P}
    (six : Nat.card {y : P // y < x} = 6)
    (nonBeat : ¬ DownBeat x) (irred : NoSameColorBeat (fun y : P => y = x))
    (link : ¬ ContractibleSpace (WithUpperSet {y : P // y < x})) :
    ∃ r ∈ SixNoncontractibleLink.representatives, ∃ ord : StrictOrder 6 r,
      Nonempty (CategoryOrder ord ≃o {y : P // y < x}) := by
  let Lower := {y : P // y < x}
  let _ : Fintype Lower := Fintype.ofFinite _
  have clean (y : Lower) : ¬ DownBeat y := by
    rintro ⟨d,below,greatest⟩
    exact (noSameColorBeat_mark_iff x).mp irred y.val d.val y.property.ne d.property.ne
      (Or.inr ⟨below,fun z belowZ => greatest ⟨z,belowZ.trans y.property⟩ belowZ⟩)
  have noGreatest (y : Lower) : ¬ ∀ z : Lower, z ≤ y := fun upper =>
    nonBeat ⟨y.val,y.property,fun z belowZ => upper ⟨z,belowZ⟩⟩
  exact SixNoncontractibleLink.classify (Nat.card_eq_fintype_card.symm.trans six) link clean noGreatest

private theorem noncontractible_upper {P : Type} [PartialOrder P] [Finite P] {x : P}
    (six : Nat.card {y : P // x < y} = 6)
    (nonBeat : ¬ UpBeat x) (irred : NoSameColorBeat (fun y : P => y = x))
    (link : ¬ ContractibleSpace (WithUpperSet {y : P // x < y})) :
    ∃ r ∈ SixNoncontractibleLink.representatives, ∃ ord : StrictOrder 6 r,
      Nonempty (CategoryOrder ord ≃o {y : P // x < y}ᵒᵈ) := by
  let Upper := {y : P // x < y}
  let DualUpper := {y : Pᵒᵈ // y < OrderDual.toDual x}
  let dual : DualUpper ≃o Upperᵒᵈ := ⟨Equiv.refl _,Iff.rfl⟩
  have dualSize : Nat.card DualUpper = 6 := (Nat.card_congr dual.toEquiv).trans six
  have dualClean : NoSameColorBeat (fun y : Pᵒᵈ => y = OrderDual.toDual x) := by
    intro point dominator same beat
    rcases beat with up | down
    · exact irred (OrderDual.ofDual point) (OrderDual.ofDual dominator) same (Or.inr up)
    · exact irred (OrderDual.ofDual point) (OrderDual.ofDual dominator) same (Or.inl down)
  have dualNotContractible : ¬ ContractibleSpace (WithUpperSet DualUpper) := by
    intro contractible
    apply link
    exact (contractible_upperSet_iff_lowerSet Upper).mpr
      ((WithUpperSet.toDualHomeomorph (α := Upperᵒᵈ)).contractibleSpace_iff.mp
        ((upperSetHomeomorph dual).contractibleSpace_iff.mp contractible))
  obtain ⟨row,membership,ord,⟨iso⟩⟩ :=
    noncontractible_lower dualSize nonBeat dualClean dualNotContractible
  exact ⟨row,membership,ord,⟨iso.trans dual⟩⟩

/-- A lower contractible five-point link and a noncontractible strict
upper link of size six give one of the finite marked attachments. -/
theorem actual_lower_five_attachment
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (size : Nat.card M.Point = 13) (actual : HasAtlasProfile M a i b j)
    (irred : NoSameColorBeat (fun y : M.Point => y = M.mark))
    (lower : ContractibleSpace (WithUpperSet {y : M.Point // y < M.mark}))
    (upper : ¬ ContractibleSpace (WithUpperSet {y : M.Point // M.mark < y}))
    (five : Nat.card {y : M.Point // y < M.mark} = 5)
    (six : Nat.card {y : M.Point // M.mark < y} = 6)
    (one : Nat.card {y : M.Point // ¬ y ≤ M.mark ∧ ¬ M.mark ≤ y} = 1) :
    ∃ other ∈ SixNoncontractibleLink.representatives,
      ∃ down ∈ ideals 5 (SmallContractibleLink.linkRows 5), ∃ up ∈ ideals 6 other,
        ∃ ord : StrictOrder 13 (rows 5 6 (SmallContractibleLink.linkRows 5) other down up),
          ∃ iso : CategoryOrder ord ≃o M.Point, iso (ThirteenDualOneOutsider.mark 5 6) = M.mark := by
  obtain ⟨_,_,nonBeat,_,_⟩ := actual_endpoints M actual
  obtain ⟨base⟩ := ThirteenContractibleLinks.lower_link_model
    (Or.inl rfl) five (not_or.mp nonBeat).2 irred lower
  obtain ⟨other,membership,_,⟨top⟩⟩ := noncontractible_upper
    six (not_or.mp nonBeat).1 irred upper
  obtain ⟨singleton⟩ := oneOutsider one
  exact ⟨other,membership,covers_actual base top singleton size⟩

/-- A lower noncontractible link of size six and a contractible strict
upper five-point link give the opposite finite attachment domain. -/
theorem actual_upper_five_attachment
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (size : Nat.card M.Point = 13) (actual : HasAtlasProfile M a i b j)
    (irred : NoSameColorBeat (fun y : M.Point => y = M.mark))
    (lower : ¬ ContractibleSpace (WithUpperSet {y : M.Point // y < M.mark}))
    (upper : ContractibleSpace (WithUpperSet {y : M.Point // M.mark < y}))
    (six : Nat.card {y : M.Point // y < M.mark} = 6)
    (five : Nat.card {y : M.Point // M.mark < y} = 5)
    (one : Nat.card {y : M.Point // ¬ y ≤ M.mark ∧ ¬ M.mark ≤ y} = 1) :
    ∃ other ∈ SixNoncontractibleLink.representatives,
      ∃ down ∈ ideals 6 other, ∃ up ∈ ideals 5 (SmallContractibleLink.linkRows 5),
        ∃ ord : StrictOrder 13 (rows 6 5 other (SmallContractibleLink.linkRows 5) down up),
          ∃ iso : CategoryOrder ord ≃o M.Point, iso (ThirteenDualOneOutsider.mark 6 5) = M.mark := by
  obtain ⟨_,_,nonBeat,_,_⟩ := actual_endpoints M actual
  obtain ⟨top⟩ := ThirteenContractibleLinks.upper_link_model (Or.inl rfl) five nonBeat irred upper
  obtain ⟨other,membership,_,⟨base⟩⟩ := noncontractible_lower six (not_or.mp nonBeat).2 irred lower
  obtain ⟨singleton⟩ := oneOutsider one
  exact ⟨other,membership,covers_actual base top singleton size⟩

#print axioms actual_lower_five_attachment
#print axioms actual_upper_five_attachment

end FiniteTopology.MarkedOrder.ThirteenOneSide
