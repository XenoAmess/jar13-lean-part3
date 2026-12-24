module

public import FiniteTopologyLSMarkedThirteenOneSideFiveSixPositive
public import FiniteTopologyLSMarkedThirteenOneSideFiveSixRoute

@[expose] public section

/-! Sound decisions for the marked representatives of the two one-outsider branches. -/

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology ThirteenDualPath

structure VerifiedPositiveAttachment where
  evidence : PositiveAttachment
  verified : evidence.check = true

def positiveRows (items : List VerifiedPositiveAttachment) : List (Fin 13 × Rows) :=
  items.map fun item => (6,item.evidence.rows)

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) :
    Fintype (CategoryOrder order) := inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) :
    DecidableEq (CategoryOrder order) := inferInstanceAs (DecidableEq (Fin n))

structure CheckedEndpointCore where
  size : Nat
  rows : Rows
  endpoint : ExplicitEndpointEvidence
  verified : endpoint.check size rows = true

structure ReducedEndpointEvidence where
  trace : List Nat
  core : CheckedEndpointCore

def ReducedEndpointEvidence.check (n : Nat) (r : Rows) (e : ReducedEndpointEvidence) : Bool :=
  reduceRows n r e.trace == some (e.core.size,e.core.rows)

theorem ReducedEndpointEvidence.sound {n a i : Nat} {r : Rows} {e : ReducedEndpointEvidence}
    (order : StrictOrder n r) (verified : e.check n r = true)
    (actual : OrderCategoryDepthAt (CategoryOrder order) 2 2 a i) :
    (a,i) = (e.core.endpoint.ordinary,1) := by
  have computation : reduceRows n r e.trace = some (e.core.size,e.core.rows) := beq_iff_eq.mp verified
  obtain ⟨reduced,invariance⟩ := reduceRows_sound order computation
  exact e.core.endpoint.sound reduced e.core.verified
    (EndpointAt.of_exact_profile ((invariance 2 2 a i).mp actual))

structure ReducedCandidateEvidence where
  pin : Fin 13
  rows : Rows
  source : ReducedEndpointEvidence
  target : ReducedEndpointEvidence

def ReducedCandidateEvidence.check (e : ReducedCandidateEvidence) : Bool :=
  e.source.check 13 e.rows && e.target.check 12 (deletionRows e.rows e.pin) &&
    (e.source.core.endpoint.ordinary == e.target.core.endpoint.ordinary)

theorem ReducedCandidateEvidence.diagonal {M : MarkedOrder.{0}} {a i b j : Nat}
    {e : ReducedCandidateEvidence} (verified : e.check = true) (order : StrictOrder 13 e.rows)
    (iso : CategoryOrder order ≃o M.Point) (pin : iso e.pin = M.mark)
    (actual : HasAtlasProfile M a i b j) : (a,i) = (b,j) := by
  obtain ⟨⟨left,right⟩,ordinary⟩ := by
    simpa only [ReducedCandidateEvidence.check,Bool.and_eq_true] using verified
  classical
  obtain ⟨_,finite,_,profiles⟩ := actual
  let _ : Finite M.Point := finite
  let _ : Fintype M.Point := Fintype.ofFinite _
  obtain ⟨_,before,after⟩ := profiles.holds
  let encoded := deletionOrder order e.pin
  have modeledSource : OrderCategoryDepthAt (CategoryOrder order) 2 2 a i :=
    before.of_orderIso iso
  have transferred : OrderCategoryDepthAt (CategoryOrder encoded) 2 2 b j :=
    after.of_orderIso (cutIso iso pin)
  have equal : (e.source.core.endpoint.ordinary,(1 : Nat)) =
      (e.target.core.endpoint.ordinary,1) := Prod.ext (beq_iff_eq.mp ordinary) rfl
  exact (ReducedEndpointEvidence.sound order left modeledSource).trans
    (equal.trans (ReducedEndpointEvidence.sound encoded right transferred).symm)

inductive OneSidedEndpointCase where
  | ordinaryOne (pin : Fin 13) (rows : Rows) (chart : CategoricalPiece)
  | diagonal (evidence : CandidateEvidence)
  | explicit (evidence : ReducedCandidateEvidence)
  | positive (pin : Fin 13) (rows : Rows) (index : Nat)

def OneSidedEndpointCase.shape : OneSidedEndpointCase → Fin 13 × Rows
  | .ordinaryOne p r _ | .positive p r _ => (p,r)
  | .diagonal e => (e.pin,e.rows)
  | .explicit e => (e.pin,e.rows)

def OneSidedEndpointCase.check (positives : List VerifiedPositiveAttachment) :
    OneSidedEndpointCase → Bool
  | .ordinaryOne _ r chart => checkCategoricalPieces 13 r [chart]
  | .diagonal e => e.check
  | .explicit e => e.check
  | .positive p r index =>
    match positives[index]? with
    | none => false
    | some item => (p == 6) && (r == item.evidence.rows)

private theorem endpointUnique {P : Type*} [PartialOrder P] {a i b j : Nat}
    (left : EndpointAt P a i) (right : EndpointAt P b j) : (a,i) = (b,j) := by
  have ordinary : a = b := le_antisymm
    (Nat.le_of_not_gt fun lt => left.1.2 b lt right.1.1)
    (Nat.le_of_not_gt fun lt => right.1.2 a lt left.1.1)
  have depth : i = j := le_antisymm
    (Nat.le_of_not_gt fun lt => left.2.2.2 j lt right.2.2.1)
    (Nat.le_of_not_gt fun lt => right.2.2.2 i lt left.2.2.1)
  exact Prod.ext ordinary depth

theorem OneSidedEndpointCase.sound {positives : List VerifiedPositiveAttachment}
    {candidate : OneSidedEndpointCase} (verified : candidate.check positives = true)
    {M : MarkedOrder.{0}} [Finite M.Point] {a i b j : Nat}
    (actual : HasAtlasProfile M a i b j)
    (order : StrictOrder 13 candidate.shape.2)
    (iso : CategoryOrder order ≃o M.Point) (pin : iso candidate.shape.1 = M.mark) :
    (a,i) = (3,1) ∧ (b,j) = (2,0) ∧ ActualAttachment M (positiveRows positives) := by
  obtain ⟨changed,_,_,source,target⟩ := actual_endpoints M actual
  cases candidate with
  | ordinaryOne p r chart =>
    have one : HasCategoricalOpenCover (WithLowerSet (CategoryOrder order)) 1 :=
      checkCategoricalPieces_sound order verified
    exact False.elim ((source.of_orderIso iso).2.1.2 0 1 (by decide) one)
  | diagonal e =>
    exact False.elim (changed (e.diagonal verified order iso pin source target))
  | explicit e =>
    exact False.elim (changed (e.diagonal verified order iso pin actual))
  | positive p r index =>
    cases selected : positives[index]? with
    | none => simp [OneSidedEndpointCase.check,selected] at verified
    | some item =>
      obtain ⟨fixed,same⟩ := by
        simpa only [OneSidedEndpointCase.check,selected,Bool.and_eq_true] using verified
      have fixedPin := beq_iff_eq.mp fixed
      have sameRow := beq_iff_eq.mp same
      subst p
      subst r
      let model := ofRows order (6 : Fin 13)
      let _ : Finite model.Point := inferInstanceAs (Finite (CategoryOrder order))
      have certified : HasAtlasProfile model 3 1 2 0 := PositiveAttachment.sound order item.verified
      obtain ⟨_,_,_,modelSource,modelTarget⟩ := actual_endpoints model certified
      have sameSource := endpointUnique (source.of_orderIso iso) modelSource
      have sameTarget := endpointUnique (target.of_orderIso (cutIso iso pin))
        (modelTarget.of_orderIso (cutIso (OrderIso.refl (CategoryOrder order)) (x := model.mark) rfl))
      refine ⟨sameSource,sameTarget,(6,item.evidence.rows),?_ ,order,iso,pin⟩
      exact List.mem_map.mpr ⟨item,List.mem_of_getElem? selected,rfl⟩

structure VerifiedOneSidedEndpoint (positives : List VerifiedPositiveAttachment) where
  evidence : OneSidedEndpointCase
  verified : evidence.check positives = true

#print axioms OneSidedEndpointCase.sound

end FiniteTopology.MarkedOrder.ThirteenOneSide
