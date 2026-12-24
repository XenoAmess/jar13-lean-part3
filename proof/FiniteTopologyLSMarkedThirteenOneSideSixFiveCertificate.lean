module

public import FiniteTopologyLSMarkedThirteenOneSideFiveSixEndpoint
public import FiniteTopologyLSMarkedThirteenOneSideGenericPositive
import all FiniteTopologyLSMarkedThirteenOneSideFiveSixPositive
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology ThirteenDualPath
open private targetProfile categoryTwo from FiniteTopologyLSMarkedThirteenOneSideFiveSixPositive

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) :
    Fintype (CategoryOrder ord) := inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) :
    DecidableEq (CategoryOrder ord) := inferInstanceAs (DecidableEq (Fin n))

theorem actualDepthOne_of_explicitCheck {n : Nat} {r : Rows} (order : StrictOrder n r)
    (positive : 0 < n) {e : ExplicitEndpointEvidence} (verified : e.check n r = true)
    {obstruction : Option HomologyObstruction} (nontrivial : obstructionCheck n r obstruction = true) :
    OrderCategoryDepthAt (CategoryOrder order) 2 2 e.ordinary 1 := by
  classical
  let P := CategoryOrder order
  let _ : Nonempty P := ⟨(⟨0,positive⟩ : Fin n)⟩
  obtain ⟨ordinary,cover⟩ := exactOrdinary_of_explicitCover order positive verified
  have level : 2 < e.ordinary := by
    simp only [ExplicitEndpointEvidence.check, Bool.and_eq_true] at verified
    exact of_decide_eq_true verified.1.1.1.1.1.1
  have noContraction := obstructionCheck_sound order positive nontrivial
  have weak := categoryTwo cover.orderRealization_of_iteratedSubdivision noContraction
  have stable := hasStableCategory_two_of_cover P
    (not_contractible_of_ordinary_category_gt_one (by omega) ordinary) cover
  have upper : Nat.find stable.1 ≤ 1 := Nat.find_min' stable.1 ⟨cover,stable.2 1⟩
  have nonzero : Nat.find stable.1 ≠ 0 := by
    intro zero
    have attained := Nat.find_spec stable.1
    rw [zero] at attained
    exact ordinary.2 2 level attained.1
  refine ⟨ordinary,weak,stable,?_⟩
  change Nat.find stable.1 = 1
  omega

theorem ReducedEndpointEvidence.profile {n : Nat} {r : Rows}
    {e : ReducedEndpointEvidence} (order : StrictOrder n r) (verified : e.check n r = true)
    (positive : 0 < e.core.size) {obstruction : Option HomologyObstruction}
    (nontrivial : obstructionCheck e.core.size e.core.rows obstruction = true) :
    OrderCategoryDepthAt (CategoryOrder order) 2 2 e.core.endpoint.ordinary 1 := by
  have equal : reduceRows n r e.trace = some (e.core.size,e.core.rows) := beq_iff_eq.mp verified
  obtain ⟨coreOrder,invariance⟩ := reduceRows_sound order equal
  apply (invariance 2 2 e.core.endpoint.ordinary 1).mpr
  exact actualDepthOne_of_explicitCheck coreOrder positive e.core.verified nontrivial

theorem actualDepthZero_of_two {n : Nat} {r : Rows}
    (order : StrictOrder n r) (positive : 0 < n)
    {charts : List CategoricalPiece} (size : charts.length = 2)
    (checked : checkCategoricalPieces n r charts = true) {obstruction : Option HomologyObstruction}
    (nontrivial : obstructionCheck n r obstruction = true) :
    OrderCategoryDepthAt (CategoryOrder order) 2 2 2 0 := by
  apply targetProfile order positive (obstructionCheck_sound order positive nontrivial)
  simpa only [size] using checkCategoricalPieces_sound order checked

theorem profile_of_marked_row_ends {r : Rows} (order : StrictOrder 13 r) (pin : Fin 13)
    {a i b j : Nat} (different : (a,i) ≠ (b,j))
    (connected : rowConnectivityCheck 13 r = true)
    (weak : greedyWeakCheck r (List.range 13) pin = true)
    (before : OrderCategoryDepthAt (CategoryOrder order) 2 2 a i)
    (after : OrderCategoryDepthAt (CategoryOrder (deletionOrder order pin)) 2 2 b j) :
    HasAtlasProfile (ofRows order pin) a i b j := by
  have connection := (rowConnectivityCheck_iff_orderComponentCount_one order).mp connected
  have weakMark := (weakWithin_iff_isWeakPoint order pin).mp
    ((greedyWeakCheck_iff order List.nodup_range (fun _ => List.mem_range.mp) pin).mp weak)
  let pointer : CategoryOrder order := pin
  let deleting := cutIso (order := order) (p := pin) (x := pointer)
    (OrderIso.refl (CategoryOrder order)) rfl
  have actualAfter : OrderCategoryDepthAt {z : CategoryOrder order // z ≠ pointer} 2 2 b j :=
    after.of_orderIso deleting.symm
  exact ⟨different,inferInstanceAs (Finite (CategoryOrder order)),connection,
    inferInstanceAs (Fintype (CategoryOrder order)),
    inferInstanceAs (DecidableEq (CategoryOrder order)),weakMark,before,actualAfter⟩

#print axioms ReducedEndpointEvidence.profile
#print axioms actualDepthZero_of_two
#print axioms profile_of_marked_row_ends

end FiniteTopology.MarkedOrder.ThirteenOneSide