module

public import FiniteTopologyLSMarkedThirteenOneSideFiveSixGeometry
public import FiniteTopologyLSMarkedThirteenDualPathModernExplicitEndpoint
public import FiniteTopologyObstructionParity
public import FiniteTopologyLSMarkedThirteenOneSideReduction

@[expose] public section

/-! Positive witnesses for the ordinary-three to ordinary-two drop
inside the one-sided singleton-outsider branch. -/

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology ThirteenDualPath

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) :
    Fintype (CategoryOrder ord) := inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) :
    DecidableEq (CategoryOrder ord) := inferInstanceAs (DecidableEq (Fin n))

def obstructionCheck (n : Nat) (r : Rows) : Option HomologyObstruction → Bool
  | none => orderEuler n r != 1
  | some w => w.checkParity n (orderComplex n r)

theorem obstructionCheck_sound {n : Nat} {r : Rows} (ord : StrictOrder n r)
    (positive : 0 < n) {certificate : Option HomologyObstruction}
    (verified : obstructionCheck n r certificate = true) :
    ¬ ContractibleSpace (OrderRealization (CategoryOrder ord)) := by
  intro contraction
  have weak := weaklyContractible_of_orderRealization_contractible (P := CategoryOrder ord) contraction
  have homology := binaryAcyclic_of_weakly_contractible ord weak.1 weak.2
  cases certificate with
  | none =>
    have different : orderEuler n r ≠ 1 := bne_iff_ne.mp verified
    exact different (orderEuler_eq_one_of_binary_acyclic ord positive homology)
  | some w => exact HomologyObstruction.checkParity_sound verified homology

private theorem categoryTwo {X : Type*} [TopologicalSpace X] (covered : HasCategoricalOpenCover X 2)
    (obstruction : ¬ ContractibleSpace X) : HasOrdinaryCategory X 2 := by
  have two := hasCategoricalOpenCover_two_iff.mp covered
  obtain ⟨opens,categorical,_⟩ := covered
  obtain ⟨point,_⟩ := (categorical 0).2
  exact HasOrdinaryCategoryTwo.hasOrdinaryCategory
    ⟨⟨point⟩,two,not_categorical_univ_of_not_contractible obstruction⟩

private theorem sourceProfile {n : Nat} {r : Rows} (ord : StrictOrder n r)
    (positive : 0 < n) (obstruction : ¬ ContractibleSpace (OrderRealization (CategoryOrder ord)))
    (ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) 3)
    (cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2) :
    OrderCategoryDepthAt (CategoryOrder ord) 2 2 3 1 := by
  classical
  let P := CategoryOrder ord
  let _ : Nonempty P := ⟨(⟨0,positive⟩ : Fin n)⟩
  have weak := categoryTwo cover.orderRealization_of_iteratedSubdivision obstruction
  have stable := hasStableCategory_two_of_cover P
    (not_contractible_of_ordinary_category_gt_one (by decide) ordinary) cover
  have upper : Nat.find stable.1 ≤ 1 := Nat.find_min' stable.1 ⟨cover,stable.2 1⟩
  have nonzero : Nat.find stable.1 ≠ 0 := by
    intro zero
    have attained := Nat.find_spec stable.1
    rw [zero] at attained
    exact ordinary.2 2 (by decide) attained.1
  refine ⟨ordinary,weak,stable,?_⟩
  change Nat.find stable.1 = 1
  omega

private theorem targetProfile {n : Nat} {r : Rows} (ord : StrictOrder n r)
    (positive : 0 < n) (obstruction : ¬ ContractibleSpace (OrderRealization (CategoryOrder ord)))
    (cover : HasCategoricalOpenCover (WithLowerSet (CategoryOrder ord)) 2) :
    OrderCategoryDepthAt (CategoryOrder ord) 2 2 2 0 := by
  classical
  let P := CategoryOrder ord
  let _ : Nonempty P := ⟨(⟨0,positive⟩ : Fin n)⟩
  let realization := HasCategoricalOpenCover.orderRealization_of_iteratedSubdivision (P := P) (k := 0) cover
  have weak := categoryTwo realization obstruction
  have notContractible : ¬ ContractibleSpace (WithLowerSet P) := by
    intro trivial
    exact weak.2 1 (by decide)
      (HasCategoricalOpenCover.orderRealization_of_iteratedSubdivision (P := P) (k := 0)
        (ordinary_category_one_of_contractible trivial).1)
  have stable := hasStableCategory_two_of_cover P notContractible (k := 0) cover
  have ordinary : HasOrdinaryCategory (WithLowerSet P) 2 := ⟨cover,stable.2 0⟩
  refine ⟨ordinary,weak,stable,?_⟩
  change Nat.find stable.1 = 0
  exact Nat.eq_zero_of_le_zero (Nat.find_min' stable.1 (show HasOrdinaryCategory
    (WithLowerSet (IteratedSubdivision P 0)) 2 from ordinary))

private theorem sourceCoverEvidence {n : Nat} {r : Rows} (ord : StrictOrder n r)
    (e : ExplicitEndpointEvidence) (level : e.ordinary = 3) (verified : e.check n r = true) :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) 3 ∧
      HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  obtain ⟨⟨⟨⟨⟨⟨_,count⟩,positive⟩,negative⟩,faceSpec⟩,matrix⟩,first⟩ := by
    simpa only [ExplicitEndpointEvidence.check,Bool.and_eq_true] using verified
  have three : HasCategoricalOpenCover (WithLowerSet (CategoryOrder ord)) 3 := by
    simpa only [level,beq_iff_eq.mp count] using checkCategoricalPieces_sound ord positive
  have negTwo : OrdinaryTwoObstructionChart.checkCoverObstruction n r 2 e.traps = true := by
    simpa only [level] using negative
  have noTwo := OrdinaryTwoObstructionChart.not_hasCategoricalOpenCover_of_check
    (order := ord) negTwo
  exact ⟨hasOrdinaryCategory_three_of_cover_and_not_two three
    (fun two => noTwo (hasCategoricalOpenCover_two_iff.mpr two)),
    checkFirstSubdivisionBeatCover_sound ord (beq_iff_eq.mp faceSpec) matrix first⟩

def sourceCertificateCheck (n : Nat) (r : Rows) (trace : List Nat)
    (evidence : ExplicitEndpointEvidence) (obstruction : Option HomologyObstruction) : Bool :=
  match reduceRows n r trace with
  | none => false
  | some (coreSize,coreRows) =>
    (0 < coreSize) && (evidence.ordinary == 3) && evidence.check coreSize coreRows &&
      obstructionCheck coreSize coreRows obstruction

theorem sourceCertificateCheck_sound {n : Nat} {r : Rows} (order : StrictOrder n r)
    {trace : List Nat} {evidence : ExplicitEndpointEvidence} {obstruction : Option HomologyObstruction}
    (verified : sourceCertificateCheck n r trace evidence obstruction = true) :
    OrderCategoryDepthAt (CategoryOrder order) 2 2 3 1 := by
  cases reduced : reduceRows n r trace with
  | none => simp [sourceCertificateCheck,reduced] at verified
  | some pair =>
    obtain ⟨coreSize,coreRows⟩ := pair
    obtain ⟨⟨⟨nonempty,level⟩,source⟩,notTrivial⟩ := by
      simpa only [sourceCertificateCheck,reduced,Bool.and_eq_true] using verified
    obtain ⟨coreOrder,invariance⟩ := reduceRows_sound order reduced
    have positive : 0 < coreSize := of_decide_eq_true nonempty
    have noSource := obstructionCheck_sound coreOrder positive notTrivial
    obtain ⟨ordinarySource,first⟩ := sourceCoverEvidence coreOrder evidence (beq_iff_eq.mp level) source
    exact (invariance 2 2 3 1).mpr (sourceProfile coreOrder positive noSource ordinarySource first)

structure PositiveAttachment where
  rows : Rows
  sourceReduction : List Nat
  source : ExplicitEndpointEvidence
  target : List CategoricalPiece
  nontrivialSource : Option HomologyObstruction
  nontrivialTarget : Option HomologyObstruction

def PositiveAttachment.check (e : PositiveAttachment) : Bool :=
  let target := deletionRows e.rows (6 : Fin 13)
  orderCheck 13 e.rows && rowConnectivityCheck 13 e.rows &&
    greedyWeakCheck e.rows (List.range 13) 6 &&
    sourceCertificateCheck 13 e.rows e.sourceReduction e.source e.nontrivialSource &&
    (e.target.length == 2) && checkCategoricalPieces 12 target e.target &&
    obstructionCheck 12 target e.nontrivialTarget

theorem PositiveAttachment.orderOfChecked {e : PositiveAttachment}
    (verified : e.check = true) : StrictOrder 13 e.rows := by
  obtain ⟨⟨⟨⟨⟨⟨lawful,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := by
    simpa only [PositiveAttachment.check,Bool.and_eq_true] using verified
  exact orderCheck_sound lawful

theorem PositiveAttachment.sound {e : PositiveAttachment}
    (ord : StrictOrder 13 e.rows) (verified : e.check = true) :
    HasAtlasProfile (ofRows ord 6) 3 1 2 0 := by
  obtain ⟨⟨⟨⟨⟨⟨_,connected⟩,weak⟩,source⟩,count⟩,target⟩,targetObstruction⟩ := by
    simpa only [PositiveAttachment.check,Bool.and_eq_true] using verified
  have isConnected := (rowConnectivityCheck_iff_orderComponentCount_one ord).mp connected
  have weakMark := (weakWithin_iff_isWeakPoint ord (6 : Fin 13)).mp
    ((greedyWeakCheck_iff ord List.nodup_range (fun _ => List.mem_range.mp) 6).mp weak)
  let del := deletionOrder ord (6 : Fin 13)
  let pointer : CategoryOrder ord := (6 : Fin 13)
  let delIso := cutIso (order := ord) (p := 6) (x := pointer)
    (OrderIso.refl (CategoryOrder ord)) rfl
  have noTarget := obstructionCheck_sound del (by decide) targetObstruction
  have cover : HasCategoricalOpenCover (WithLowerSet (CategoryOrder del)) 2 := by
    simpa only [beq_iff_eq.mp count] using checkCategoricalPieces_sound del target
  have before := sourceCertificateCheck_sound ord source
  have after := targetProfile del (by decide) noTarget cover
  have transferred : OrderCategoryDepthAt {z : CategoryOrder ord // z ≠ pointer} 2 2 2 0 :=
    after.of_orderIso delIso.symm
  exact ⟨by decide,inferInstanceAs (Finite (CategoryOrder ord)),isConnected,
    inferInstanceAs (Fintype (CategoryOrder ord)),inferInstanceAs (DecidableEq (CategoryOrder ord)),
    weakMark,before,transferred⟩

#print axioms PositiveAttachment.sound

end FiniteTopology.MarkedOrder.ThirteenOneSide
