module

public import FiniteTopologyLSMarkedThirteenElevenUpperLinkFilter

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology StrictLinkRoster

def checkElevenUpperCoverage (n : Nat) (base : Rows)
    (routes : List (ExtensionLabelRoute n)) : Bool :=
  let covered := maximalRouteMasks routes
  let masks := (List.finRange n).map fun j => (j,predecessorMask n base j)
  (List.range (2^n)).all fun below => covered.testBit below ||
    !maximalIdealFromMasks n masks below ||
    !elevenUpperLinkTest (n+1) (appendDownUp n base ⟨below,0⟩)

theorem checkElevenUpperCoverage_find {n below : Nat}
    {base : Rows} {routes : List (ExtensionLabelRoute n)}
    (checked : checkElevenUpperCoverage n base routes = true)
    (admissible : (DownUpDescriptor.mk below 0).Admissible n base)
    (noPrincipal : ¬ ∃ w : Fin n, ∀ i : Fin n,
      below.testBit i = true ↔ i = w ∨ strict base i w = true)
    (eligible : elevenUpperLinkTest (n+1) (appendDownUp n base ⟨below,0⟩) = true) :
    ∃ route ∈ routes, route.lowerMask = below := by
  have prop := List.all_eq_true.mp checked below (List.mem_range.mpr admissible.1)
  have known := maximalExtensionCheck_complete admissible noPrincipal
  rw [maximalIdealFromMasks_eq _ _ _ admissible.1,known,eligible] at prop
  simp only [Bool.not_true,Bool.or_false] at prop
  rw [maximalRouteMasks_testBit] at prop
  obtain ⟨route,listed,mask⟩ := List.any_eq_true.mp prop
  exact ⟨route,listed,beq_iff_eq.mp mask⟩

def checkElevenUpperBucketSlot (n priorWidth targetWidth offset : Nat)
    (prior next : Array (Array Rows)) (route : Array (List (ExtensionLabelRoute n))) (slot : Nat) : Bool :=
  match extensionTarget priorWidth prior (offset+slot) with
  | none => true
  | some rows =>
    match route[slot]? with
    | none => false
    | some witness => checkElevenUpperCoverage n rows witness &&
        checkMaximalBucketLabelsPacked n targetWidth rows next witness

def checkElevenUpperBucketBatch (n priorWidth targetWidth slots offset : Nat)
    (prior next : Array (Array Rows)) (route : Array (List (ExtensionLabelRoute n))) : Bool :=
  (List.range slots).all (checkElevenUpperBucketSlot n priorWidth targetWidth offset prior next route)

theorem CoversElevenUpperLinks.step_by_pruned_bucket_batches {n priorWidth targetWidth slots count : Nat}
    {prior next : Array (Array Rows)} {witness : Nat → Array (List (ExtensionLabelRoute n))}
    (previous : CoversDownBeatFreeOrders n (extensionTargets prior))
    (priorPositive : 0 < priorWidth) (slotsPositive : 0 < slots)
    (uniform : ∀ part ∈ prior.toList, part.size ≤ priorWidth)
    (enough : prior.size * priorWidth ≤ count * slots)
    (checked : ∀ batch < count,
      checkElevenUpperBucketBatch n priorWidth targetWidth slots (batch * slots) prior next
        (witness batch) = true) :
    CoversElevenUpperLinks (n+1) (extensionTargets next) := by
  intro P _ _ size condition
  obtain ⟨base,listed,desc,valid,aboveEmpty,free,order,⟨orig⟩⟩ :=
    maximal_extension_of_downbeat_free_order previous P size condition.noDown
  obtain ⟨index,bound,located⟩ := extensionTarget_of_mem priorPositive uniform listed
  have quotient : index / slots < count := (Nat.div_lt_iff_lt_mul slotsPositive).mpr
    (bound.trans_le enough)
  have remainder : index % slots < slots := Nat.mod_lt index slotsPositive
  have verified := checked (index/slots) quotient
  have test := List.all_eq_true.mp verified (index%slots) (List.mem_range.mpr remainder)
  have recovered : index / slots * slots + index % slots = index := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod index slots
  unfold checkElevenUpperBucketSlot at test
  rw [recovered,located] at test
  cases available : (witness (index/slots))[index%slots]? with
  | none => simp [available] at test
  | some paths =>
    rw [available] at test
    obtain ⟨covers,labels⟩ := Bool.and_eq_true_iff.mp test
    cases desc with
    | mk below above =>
      change above = 0 at aboveEmpty
      subst above
      have eligible := elevenUpperLinkTest_of_conditions order P orig condition
      obtain ⟨route,saved,lower⟩ := checkElevenUpperCoverage_find covers valid free eligible
      have atRoute := List.all_eq_true.mp (checkMaximalBucketLabelsPacked_sound labels) route saved
      cases found : extensionTarget targetWidth next route.representative with
      | none => simp [found] at atRoute
      | some target =>
        have same : Isomorphic (n+1) (appendDownUp n base ⟨below,0⟩) target := by
          apply isoFromLabelsCheck_sound (labels := route.labels)
          simpa only [found,lower] using atRoute
        let targetOrder := strictOrder_of_isomorphic_rows order same
        obtain ⟨iso⟩ := (isomorphic_iff_orderIso order targetOrder).mp same
        let transported : CategoryOrder order ≃o CategoryOrder targetOrder := iso
        exact ⟨target,extensionTarget_mem found,targetOrder,⟨transported.symm.trans orig⟩⟩

#print axioms checkElevenUpperCoverage_find
#print axioms CoversElevenUpperLinks.step_by_pruned_bucket_batches

end FiniteTopology.MarkedOrder.ThirteenOneSide
