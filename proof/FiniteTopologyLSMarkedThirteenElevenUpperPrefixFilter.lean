module

public import FiniteTopologyLSMarkedThirteenElevenUpperIndexedFilter
public import FiniteTopologyLSMarkedStrictLinkAugmentationPrefixIdeals

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology StrictLinkRoster

def checkElevenUpperCoveragePrefix (n : Nat) (base : Rows)
    (routes : List (ExtensionLabelRoute n)) : Bool :=
  let minima := minimalRows n base
  let covered := maximalRouteMasks routes
  let principal := idealMaskUnion (principalIdealMasks n base)
  (prefixIdealMasks base n).all fun below =>
    covered.testBit below || principal.testBit below || !elevenMaximalLinkTest n base minima below

theorem checkElevenUpperCoveragePrefix_sound {n : Nat} {base : Rows}
    {routes : List (ExtensionLabelRoute n)}
    (packed : checkElevenUpperCoveragePrefix n base routes = true) :
    checkIndexedElevenUpperCoverage n base routes = true := by
  apply List.all_eq_true.mpr
  intro below contains
  have bound := List.mem_range.mp contains
  cases legal : maximalExtensionCheck n base below
  · have bad := (maximalIdealFromMasks_eq n below base bound).trans legal
    change (_ || !maximalIdealFromMasks n _ below || _) = true
    simp [bad]
  · have good := (maximalIdealFromMasks_eq n below base bound).trans legal
    have closed (i j : Fin n) (edge : strict base i j = true) (chosen : below.testBit j = true) :
        below.testBit i = true := by
      have left := (Bool.and_eq_true_iff.mp legal).1
      have value := List.all_eq_true.mp (List.all_eq_true.mp left i (List.mem_finRange i)) j (List.mem_finRange j)
      simpa [edge,chosen] using value
    have provided := List.all_eq_true.mp packed below (mem_prefixIdealMasks_of_ideal bound closed)
    change (_ || (idealMaskUnion (principalIdealMasks n base)).testBit below || _) = true at provided
    rw [principalIdealMasks_absent bound legal,Bool.or_false] at provided
    change (_ || !maximalIdealFromMasks n _ below || _) = true
    simpa only [good,Bool.not_true,Bool.or_false] using provided

def checkIndexedElevenUpperSlotPrefix (n offset : Nat) (prior target : ExtensionBucketRoster)
    (routes : Array (List (ExtensionLabelRoute n))) (slot : Nat) : Bool :=
  match prior.get? (offset+slot) with
  | none => true
  | some base =>
    match routes[slot]? with
    | none => false
    | some evidence =>
      checkElevenUpperCoveragePrefix n base evidence && checkIndexedRouteLabels n base target evidence

theorem checkIndexedElevenUpperSlotPrefix_sound {n offset slot : Nat} {prior target : ExtensionBucketRoster}
    {routes : Array (List (ExtensionLabelRoute n))}
    (checked : checkIndexedElevenUpperSlotPrefix n offset prior target routes slot = true) :
    checkIndexedElevenUpperSlot n offset prior target routes slot = true := by
  unfold checkIndexedElevenUpperSlotPrefix at checked
  unfold checkIndexedElevenUpperSlot
  cases row : prior.get? (offset+slot) with
  | none => simp
  | some base =>
    simp only [row] at checked
    cases recorded : routes[slot]? with
    | none => simp [recorded] at checked
    | some evidence =>
      simp only [recorded] at checked
      obtain ⟨covers,labels⟩ := Bool.and_eq_true_iff.mp checked
      exact Bool.and_eq_true_iff.mpr ⟨checkElevenUpperCoveragePrefix_sound covers,labels⟩

#print axioms checkElevenUpperCoveragePrefix_sound
#print axioms checkIndexedElevenUpperSlotPrefix_sound

end FiniteTopology.MarkedOrder.ThirteenOneSide
