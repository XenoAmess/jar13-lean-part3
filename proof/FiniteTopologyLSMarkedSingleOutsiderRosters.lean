module

public import FiniteTopologyLSMarkedStrictLinkRoster
public import FiniteTopologyLSMarkedThirteenDualOneOutsiderModernGeometry
public import FiniteTopologyLSMarkedThirteenDualPathModernAtlasSupport

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology ThirteenDualOneOutsider ThirteenDualPath

def ClassifiesStrictLinks (n : Nat) (wanted : Bool) (roster : List Rows) : Prop :=
  ∀ (P : Type) [PartialOrder P] [Finite P], Nat.card P = n →
    (ContractibleSpace (WithUpperSet P) ↔ wanted = true) →
    (∀ y : P, ¬ DownBeat y) → (∀ y : P, ¬ ∀ z : P, z ≤ y) →
      ∃ r ∈ roster, ∃ order : StrictOrder n r, Nonempty (CategoryOrder order ≃o P)

theorem classifies_strict_links_of_test {n : Nat} {roster : List Rows} {wanted : Bool}
    (test : (withoutDownBeat n).all (StrictLinkRoster.test n wanted roster) = true) :
    ClassifiesStrictLinks n wanted roster := by
  intro P _ _ size fits noDown noGreatest
  let _ : Fintype P := Fintype.ofFinite _
  exact StrictLinkRoster.classify (Nat.card_eq_fintype_card.symm.trans size) test fits noDown noGreatest

theorem lower_link_of_classified {P : Type} [PartialOrder P] [Finite P] {x : P} {n : Nat}
    {roster : List Rows} {wanted : Bool}
    (classifies : ClassifiesStrictLinks n wanted roster)
    (size : Nat.card {y : P // y < x} = n)
    (nonBeat : ¬ DownBeat x) (irred : NoSameColorBeat (fun y : P => y = x))
    (fits : ContractibleSpace (WithUpperSet {y : P // y < x}) ↔ wanted = true) :
    ∃ r ∈ roster, ∃ order : StrictOrder n r, Nonempty (CategoryOrder order ≃o {y : P // y < x}) := by
  let Lower := {y : P // y < x}
  have clean (y : Lower) : ¬ DownBeat y := by
    rintro ⟨d,below,greatest⟩
    exact (noSameColorBeat_mark_iff x).mp irred y.val d.val y.property.ne d.property.ne
      (Or.inr ⟨below,fun z belowZ => greatest ⟨z,belowZ.trans y.property⟩ belowZ⟩)
  have noGreatest (y : Lower) : ¬ ∀ z : Lower, z ≤ y := fun above =>
    nonBeat ⟨y.val,y.property,fun z belowZ => above ⟨z,belowZ⟩⟩
  exact classifies Lower size fits clean noGreatest

theorem lower_link_of_roster {P : Type} [PartialOrder P] [Finite P] {x : P} {n : Nat}
    {roster : List Rows} {wanted : Bool}
    (verified : (withoutDownBeat n).all (StrictLinkRoster.test n wanted roster) = true)
    (size : Nat.card {y : P // y < x} = n)
    (nonBeat : ¬ DownBeat x) (irred : NoSameColorBeat (fun y : P => y = x))
    (fits : ContractibleSpace (WithUpperSet {y : P // y < x}) ↔ wanted = true) :
    ∃ r ∈ roster, ∃ order : StrictOrder n r, Nonempty (CategoryOrder order ≃o {y : P // y < x}) :=
  lower_link_of_classified (classifies_strict_links_of_test verified) size nonBeat irred fits

theorem upper_link_of_classified {P : Type} [PartialOrder P] [Finite P] {x : P} {n : Nat}
    {roster : List Rows} {wanted : Bool}
    (classifies : ClassifiesStrictLinks n wanted roster)
    (size : Nat.card {y : P // x < y} = n)
    (nonBeat : ¬ UpBeat x) (irred : NoSameColorBeat (fun y : P => y = x))
    (fits : ContractibleSpace (WithUpperSet {y : P // x < y}) ↔ wanted = true) :
    ∃ r ∈ roster, ∃ order : StrictOrder n r, Nonempty (CategoryOrder order ≃o {y : P // x < y}ᵒᵈ) := by
  let Upper := {y : P // x < y}
  let DualUpper := {y : Pᵒᵈ // y < OrderDual.toDual x}
  let dual : DualUpper ≃o Upperᵒᵈ := ⟨Equiv.refl _,Iff.rfl⟩
  have dualSize : Nat.card DualUpper = n := (Nat.card_congr dual.toEquiv).trans size
  have dualClean : NoSameColorBeat (fun y : Pᵒᵈ => y = OrderDual.toDual x) := by
    intro point dominator same beat
    rcases beat with up | down
    · exact irred (OrderDual.ofDual point) (OrderDual.ofDual dominator) same (Or.inr up)
    · exact irred (OrderDual.ofDual point) (OrderDual.ofDual dominator) same (Or.inl down)
  have dualFits : ContractibleSpace (WithUpperSet DualUpper) ↔ wanted = true :=
    ((upperSetHomeomorph dual).contractibleSpace_iff.trans
      (WithUpperSet.toDualHomeomorph (α := Upperᵒᵈ)).contractibleSpace_iff).trans
      ((contractible_upperSet_iff_lowerSet Upper).symm.trans fits)
  obtain ⟨row,listed,order,⟨iso⟩⟩ := lower_link_of_classified classifies dualSize nonBeat dualClean dualFits
  exact ⟨row,listed,order,⟨iso.trans dual⟩⟩

theorem upper_link_of_roster {P : Type} [PartialOrder P] [Finite P] {x : P} {n : Nat}
    {roster : List Rows} {wanted : Bool}
    (verified : (withoutDownBeat n).all (StrictLinkRoster.test n wanted roster) = true)
    (size : Nat.card {y : P // x < y} = n)
    (nonBeat : ¬ UpBeat x) (irred : NoSameColorBeat (fun y : P => y = x))
    (fits : ContractibleSpace (WithUpperSet {y : P // x < y}) ↔ wanted = true) :
    ∃ r ∈ roster, ∃ order : StrictOrder n r, Nonempty (CategoryOrder order ≃o {y : P // x < y}ᵒᵈ) :=
  upper_link_of_classified (classifies_strict_links_of_test verified) size nonBeat irred fits

theorem single_outsider_attach_classified_links
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j l u : Nat}
    {lowerRows upperRows : List Rows} {lowerWanted upperWanted : Bool}
    (validLower : ClassifiesStrictLinks l lowerWanted lowerRows)
    (validUpper : ClassifiesStrictLinks u upperWanted upperRows)
    (size : Nat.card M.Point = l + 1 + u + 1) (actual : HasAtlasProfile M a i b j)
    (irred : NoSameColorBeat (fun y : M.Point => y = M.mark))
    (countLower : Nat.card {y : M.Point // y < M.mark} = l)
    (countUpper : Nat.card {y : M.Point // M.mark < y} = u)
    (fitsLower : ContractibleSpace (WithUpperSet {y : M.Point // y < M.mark}) ↔ lowerWanted = true)
    (fitsUpper : ContractibleSpace (WithUpperSet {y : M.Point // M.mark < y}) ↔ upperWanted = true)
    (one : Nat.card {y : M.Point // ¬ y ≤ M.mark ∧ ¬ M.mark ≤ y} = 1) :
    ∃ low ∈ lowerRows, ∃ high ∈ upperRows,
      ∃ down ∈ ideals l low, ∃ up ∈ ideals u high,
        ∃ order : StrictOrder (l + 1 + u + 1) (rows l u low high down up),
          ∃ iso : CategoryOrder order ≃o M.Point, iso (ThirteenDualOneOutsider.mark l u) = M.mark := by
  obtain ⟨_,_,nonBeat,_,_⟩ := actual_endpoints M actual
  obtain ⟨lo,listedLo,_,⟨bottom⟩⟩ :=
    lower_link_of_classified validLower countLower (not_or.mp nonBeat).2 irred fitsLower
  obtain ⟨hi,listedHi,_,⟨top⟩⟩ :=
    upper_link_of_classified validUpper countUpper (not_or.mp nonBeat).1 irred fitsUpper
  obtain ⟨unique⟩ := oneOutsider one
  exact ⟨lo,listedLo,hi,listedHi,covers_actual bottom top unique size⟩

theorem single_outsider_attach_rosters
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j l u : Nat}
    {lowerRows upperRows : List Rows} {lowerWanted upperWanted : Bool}
    (verifiedLower : (withoutDownBeat l).all (StrictLinkRoster.test l lowerWanted lowerRows) = true)
    (verifiedUpper : (withoutDownBeat u).all (StrictLinkRoster.test u upperWanted upperRows) = true)
    (size : Nat.card M.Point = l + 1 + u + 1) (actual : HasAtlasProfile M a i b j)
    (irred : NoSameColorBeat (fun y : M.Point => y = M.mark))
    (countLower : Nat.card {y : M.Point // y < M.mark} = l)
    (countUpper : Nat.card {y : M.Point // M.mark < y} = u)
    (fitsLower : ContractibleSpace (WithUpperSet {y : M.Point // y < M.mark}) ↔ lowerWanted = true)
    (fitsUpper : ContractibleSpace (WithUpperSet {y : M.Point // M.mark < y}) ↔ upperWanted = true)
    (one : Nat.card {y : M.Point // ¬ y ≤ M.mark ∧ ¬ M.mark ≤ y} = 1) :
    ∃ low ∈ lowerRows, ∃ high ∈ upperRows,
      ∃ down ∈ ideals l low, ∃ up ∈ ideals u high,
        ∃ order : StrictOrder (l + 1 + u + 1) (rows l u low high down up),
          ∃ iso : CategoryOrder order ≃o M.Point, iso (ThirteenDualOneOutsider.mark l u) = M.mark :=
  single_outsider_attach_classified_links M (classifies_strict_links_of_test verifiedLower)
    (classifies_strict_links_of_test verifiedUpper) size actual irred countLower countUpper
    fitsLower fitsUpper one

#print axioms lower_link_of_roster
#print axioms upper_link_of_roster
#print axioms single_outsider_attach_rosters
#print axioms single_outsider_attach_classified_links

end FiniteTopology.MarkedOrder.ThirteenOneSide