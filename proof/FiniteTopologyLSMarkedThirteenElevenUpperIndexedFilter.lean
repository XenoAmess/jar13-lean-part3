module

public import FiniteTopologyLSMarkedThirteenElevenUpperLinkPrunedStep
public import FiniteTopologyLSMarkedStrictLinkAugmentationIndexedRoster

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology StrictLinkRoster
open ThirteenDualPath.Arithmetic (bits_bound bits_testBit)

theorem maximal_hasGreatest_eq {n below : Nat} (base : Rows) (bound : below < 2^n) :
    hasGreatest (n+1) (appendDownUp n base ⟨below,0⟩) = (below == 2^n-1) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro found
    obtain ⟨top,_,dominating⟩ := List.any_eq_true.mp found
    have topIsLast : top = Fin.last n := by
      induction top using Fin.lastCases with
      | last => rfl
      | cast p =>
        have last := List.all_eq_true.mp dominating (Fin.last n) (List.mem_finRange _)
        change ((Fin.last n == p.castSucc) ||
          strict (appendDownUp n base ⟨below,0⟩) (Fin.last n) p.castSucc) = true at last
        rw [appendDownUp_last_old] at last
        have different : Fin.last n ≠ p.castSucc := (Fin.castSucc_ne_last p).symm
        simp [different] at last
    subst top
    apply beq_iff_eq.mpr
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hi : i < n
    · let p : Fin n := ⟨i,hi⟩
      have observed := List.all_eq_true.mp dominating p.castSucc (List.mem_finRange _)
      change ((p.castSucc == Fin.last n) ||
        strict (appendDownUp n base ⟨below,0⟩) p.castSucc (Fin.last n)) = true at observed
      rw [appendDownUp_old_last] at observed
      have distinct : (p.castSucc == Fin.last n) = false := beq_eq_false_iff_ne.mpr (Fin.castSucc_ne_last p)
      simpa only [distinct,Bool.false_or,hi,decide_true,p] using observed
    · simp only [hi,decide_false]
      exact Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  · intro saved
    have all := beq_iff_eq.mp saved
    apply List.any_eq_true.mpr
    refine ⟨Fin.last n,List.mem_finRange _,List.all_eq_true.mpr fun x _ => ?_⟩
    induction x using Fin.lastCases with
    | last => simp
    | cast p =>
      change ((p.castSucc == Fin.last n) ||
        strict (appendDownUp n base ⟨below,0⟩) p.castSucc (Fin.last n)) = true
      rw [appendDownUp_old_last,all]
      simp [p.isLt]

theorem predecessorMask_maximal_old {n : Nat} (base : Rows) (below : Nat) (p : Fin n) :
    predecessorMask (n+1) (appendDownUp n base ⟨below,0⟩) p.castSucc = predecessorMask n base p := by
  unfold predecessorMask
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have up : i < n+1 := by omega
    rw [bits_testBit _ hi,bits_testBit _ up]
    exact appendDownUp_old_old base ⟨below,0⟩ ⟨i,hi⟩ p
  have smaller := Nat.testBit_lt_two_pow ((bits_bound (fun i => strict base i p) n).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : n ≤ i)))
  rw [smaller]
  by_cases eq : i = n
  · subst i
    rw [bits_testBit _ (by omega : n < n+1)]
    exact (appendDownUp_last_old base ⟨below,0⟩ p).trans (Nat.zero_testBit _)
  · exact Nat.testBit_lt_two_pow
      ((bits_bound (fun i => strict (appendDownUp n base ⟨below,0⟩) i p.castSucc) (n+1)).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega)))

theorem predecessorMask_maximal_last {n below : Nat} (base : Rows) (bound : below < 2^n) :
    predecessorMask (n+1) (appendDownUp n base ⟨below,0⟩) (Fin.last n) = below := by
  unfold predecessorMask
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · rw [bits_testBit _ (by omega : i < n+1)]
    exact appendDownUp_old_last base ⟨below,0⟩ (⟨i,hi⟩ : Fin n)
  rw [Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n ≤ i)))]
  by_cases eq : i = n
  · subst i
    rw [bits_testBit _ (by omega : n < n+1)]
    exact appendDownUp_last_last n base ⟨below,0⟩
  · exact Nat.testBit_lt_two_pow
      ((bits_bound (fun i => strict (appendDownUp n base ⟨below,0⟩) i (Fin.last n)) (n+1)).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega)))

def minimalRows (n : Nat) (r : Rows) : Nat :=
  ((List.finRange n).filter fun p => predecessorMask n r p == 0).length

theorem minimalRows_maximal_eq {n below : Nat} (base : Rows) (bound : below < 2^n) :
    minimalRows (n+1) (appendDownUp n base ⟨below,0⟩) =
      minimalRows n base + (if below = 0 then 1 else 0) := by
  unfold minimalRows
  conv => lhs; rw [List.finRange_succ_last]
  simp only [List.filter_append,List.filter_map,Function.comp_def,
    predecessorMask_maximal_old,List.length_append,List.length_map,List.filter_cons,List.filter_nil]
  rw [predecessorMask_maximal_last base bound]
  by_cases zero : below = 0 <;> simp [zero]

def elevenMaximalLinkTest (n : Nat) (base : Rows) (minima below : Nat) : Bool :=
  (below != 2^n-1) &&
    decide (3 ≤ minima+(if below = 0 then 1 else 0)) &&
    greedyBeatContraction (appendDownUp n base ⟨below,0⟩) (n+1) (List.range (n+1))

theorem elevenMaximalLinkTest_eq {n below : Nat} (base : Rows) (bound : below < 2^n) :
    elevenMaximalLinkTest n base (minimalRows n base) below =
      elevenUpperLinkTest (n+1) (appendDownUp n base ⟨below,0⟩) := by
  unfold elevenUpperLinkTest elevenMaximalLinkTest
  rw [maximal_hasGreatest_eq base bound]
  change _ = (!(below == 2^n-1) && decide (3 ≤ minimalRows (n+1) (appendDownUp n base ⟨below,0⟩)) && _)
  rw [minimalRows_maximal_eq base bound]
  rfl

#print axioms maximal_hasGreatest_eq
#print axioms minimalRows_maximal_eq
#print axioms elevenMaximalLinkTest_eq


def checkIndexedElevenUpperCoverage (n : Nat) (base : Rows)
    (routes : List (ExtensionLabelRoute n)) : Bool :=
  let minima := minimalRows n base
  let covered := maximalRouteMasks routes
  let masks := (List.finRange n).map fun j => (j,predecessorMask n base j)
  (List.range (2^n)).all fun below => covered.testBit below ||
    !maximalIdealFromMasks n masks below || !elevenMaximalLinkTest n base minima below

theorem checkIndexedElevenUpperCoverage_eq {n : Nat} {base : Rows}
    {routes : List (ExtensionLabelRoute n)} :
    checkIndexedElevenUpperCoverage n base routes = checkElevenUpperCoverage n base routes := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkIndexedElevenUpperCoverage,checkElevenUpperCoverage,List.all_eq_true,List.mem_range]
  constructor <;> intro checked below valid
  · simpa only [elevenMaximalLinkTest_eq base valid] using checked below valid
  · simpa only [elevenMaximalLinkTest_eq base valid] using checked below valid

def checkIndexedElevenUpperSlot (n offset : Nat) (prior target : ExtensionBucketRoster)
    (routes : Array (List (ExtensionLabelRoute n))) (slot : Nat) : Bool :=
  match prior.get? (offset+slot) with
  | none => true
  | some base =>
    match routes[slot]? with
    | none => false
    | some evidence =>
      checkIndexedElevenUpperCoverage n base evidence && checkIndexedRouteLabels n base target evidence

def checkIndexedElevenUpperBatch (n slots offset : Nat) (prior target : ExtensionBucketRoster)
    (routes : Array (List (ExtensionLabelRoute n))) : Bool :=
  (List.range slots).all (checkIndexedElevenUpperSlot n offset prior target routes)

theorem CoversElevenUpperLinks.step_by_pruned_indexed_batches {n slots count : Nat}
    {prior target : ExtensionBucketRoster} {witness : Nat → Array (List (ExtensionLabelRoute n))}
    (previous : CoversDownBeatFreeOrders n prior.represented)
    (priorPositive : 0 < prior.width) (slotsPositive : 0 < slots)
    (uniform : ∀ i, (prior.part i).size ≤ prior.width)
    (enough : prior.count*prior.width ≤ count*slots)
    (checked : ∀ batch < count,
      checkIndexedElevenUpperBatch n slots (batch*slots) prior target (witness batch) = true) :
    CoversElevenUpperLinks (n+1) target.represented := by
  intro P _ _ size condition
  obtain ⟨base,listed,desc,valid,aboveEmpty,free,order,⟨orig⟩⟩ :=
    maximal_extension_of_downbeat_free_order previous P size condition.noDown
  obtain ⟨index,bound,located⟩ := prior.get_of_mem priorPositive uniform listed
  have quotient : index/slots < count := (Nat.div_lt_iff_lt_mul slotsPositive).mpr
    (bound.trans_le enough)
  have remainder : index%slots < slots := Nat.mod_lt index slotsPositive
  have verified := checked (index/slots) quotient
  have test := List.all_eq_true.mp verified (index%slots) (List.mem_range.mpr remainder)
  have recovered : index/slots*slots+index%slots = index := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod index slots
  unfold checkIndexedElevenUpperSlot at test
  rw [recovered,located] at test
  cases available : (witness (index/slots))[index%slots]? with
  | none => simp [available] at test
  | some paths =>
    rw [available] at test
    obtain ⟨packed,labels⟩ := Bool.and_eq_true_iff.mp test
    have covers := checkIndexedElevenUpperCoverage_eq ▸ packed
    cases desc with
    | mk below above =>
      change above = 0 at aboveEmpty
      subst above
      have eligible := elevenUpperLinkTest_of_conditions order P orig condition
      obtain ⟨route,saved,lower⟩ := checkElevenUpperCoverage_find covers valid free eligible
      have atRoute := List.all_eq_true.mp labels route saved
      cases found : target.get? route.representative with
      | none => simp [found] at atRoute
      | some row =>
        simp only [found,lower] at atRoute
        have same : Isomorphic (n+1) (appendDownUp n base ⟨below,0⟩) row :=
          isoFromLabelsCheck_sound (packedRelabelCheck_implies_isoFromLabelsCheck atRoute)
        let targetOrder := strictOrder_of_isomorphic_rows order same
        obtain ⟨iso⟩ := (isomorphic_iff_orderIso order targetOrder).mp same
        let transported : CategoryOrder order ≃o CategoryOrder targetOrder := iso
        exact ⟨row,target.mem_of_get found,targetOrder,⟨transported.symm.trans orig⟩⟩

#print axioms checkIndexedElevenUpperCoverage_eq
#print axioms CoversElevenUpperLinks.step_by_pruned_indexed_batches

end FiniteTopology.MarkedOrder.ThirteenOneSide
