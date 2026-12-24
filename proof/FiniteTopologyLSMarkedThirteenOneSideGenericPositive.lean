module

public import FiniteTopologyLSMarkedThirteenOneSideCompactMatrix
import all FiniteTopologyLSMarkedThirteenOneSideFiveSixPositive
import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! A positive subdivision endpoint can have any certified ordinary category above two. -/

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology ThirteenDualPath
open private categoryTwo from FiniteTopologyLSMarkedThirteenOneSideFiveSixPositive

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) :
    Fintype (CategoryOrder order) := inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) :
    DecidableEq (CategoryOrder order) := inferInstanceAs (DecidableEq (Fin n))

theorem exactOrdinary_of_explicitCover {n : Nat} {r : Rows} (order : StrictOrder n r)
    (positive : 0 < n) {e : ExplicitEndpointEvidence} (proof : e.check n r = true) :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder order)) e.ordinary ∧
      HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  obtain ⟨⟨⟨⟨⟨⟨large,count⟩,pieces⟩,traps⟩,faces⟩,matrix⟩,first⟩ := by
    simpa only [ExplicitEndpointEvidence.check,Bool.and_eq_true] using proof
  have enough : HasCategoricalOpenCover (WithLowerSet (CategoryOrder order)) e.ordinary := by
    simpa only [beq_iff_eq.mp count] using checkCategoricalPieces_sound order pieces
  have noCover := OrdinaryTwoObstructionChart.not_hasCategoricalOpenCover_of_check (order := order) traps
  refine ⟨⟨enough,?_⟩,checkFirstSubdivisionBeatCover_sound order (beq_iff_eq.mp faces) matrix first⟩
  intro degree smaller covered
  obtain ⟨charts,categorical,full⟩ := covered
  let x : CategoryOrder order := ⟨0,positive⟩
  obtain ⟨point,_⟩ := full (WithLowerSet.toLowerSet x)
  have nonzero : 0 < degree := Nat.zero_lt_of_lt point.isLt
  have room : degree ≤ e.ordinary - 1 := by omega
  let extend (i : Fin (e.ordinary-1)) : Fin degree :=
    if h : i.val < degree then ⟨i.val,h⟩ else ⟨0,nonzero⟩
  apply noCover
  refine ⟨charts ∘ extend,fun i => categorical (extend i),?_⟩
  intro p
  obtain ⟨j,found⟩ := full p
  exact ⟨⟨j,j.isLt.trans_le room⟩,by simpa [Function.comp_def,extend,j.isLt] using found⟩

theorem actualDepthOne_of_compactCheck {n : Nat} {r : Rows} (order : StrictOrder n r)
    (positive : 0 < n) {e : ExplicitEndpointEvidence} (certificate : compactEndpointCheck n r e = true)
    {obstruction : Option HomologyObstruction} (nontrivial : obstructionCheck n r obstruction = true) :
    OrderCategoryDepthAt (CategoryOrder order) 2 2 e.ordinary 1 := by
  classical
  let P := CategoryOrder order
  let _ : Nonempty P := ⟨(⟨0,positive⟩ : Fin n)⟩
  have verified := compactEndpointCheck_sound certificate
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

#print axioms exactOrdinary_of_explicitCover
#print axioms actualDepthOne_of_compactCheck

end FiniteTopology.MarkedOrder.ThirteenOneSide
