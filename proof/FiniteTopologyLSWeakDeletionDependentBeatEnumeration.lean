module

public import FiniteTopologyLSWeakDeletionDependentBeatMasks
public import FiniteTopologyWeakDescriptorEnumeration
import all FiniteTopologyBeatDescriptorEnumeration
import all FiniteTopologyWeakDescriptorEnumeration
import Batteries.Tactic.OpenPrivate

@[expose] public section
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

/-! Exact submask coverage for the two dependent insertion orientations. -/

namespace FiniteTopology.DependentBeatScanner

open private eq_mask_of_bits from FiniteTopologyBeatDescriptorEnumeration
open private separate_required xor_is_extra from FiniteTopologyWeakDescriptorEnumeration

def predecessorMask (above : Bool) (n : Nat) (r : Rows) (i : Nat) : Nat :=
  if above then extensionAbove n r i else extensionBelow n r i

def predecessorWithSelf (above : Bool) (n : Nat) (r : Rows) (i : Nat) : Nat :=
  if above then extensionPrincipalUpper n r i else extensionPrincipalLower n r i

def successorWithSelf (above : Bool) (n : Nat) (r : Rows) (i : Nat) : Nat :=
  if above then extensionPrincipalLower n r i else extensionPrincipalUpper n r i

def descriptorOf (above : Bool) (opposite principal : Nat) : DownUpDescriptor :=
  if above then ⟨principal, opposite⟩ else ⟨opposite, principal⟩

private theorem predecessorMask_bit {n : Nat} (above : Bool) (r : Rows) (c i : Fin n) :
    (predecessorMask above n r c).testBit i = directionalStrict above r i c := by
  cases above
  · exact testBit_extensionBelow r c i
  · exact testBit_extensionAbove r c i

private theorem predecessorWithSelf_bit {n : Nat} (above : Bool) (r : Rows) (c i : Fin n) :
    (predecessorWithSelf above n r c).testBit i = true ↔
      i = c ∨ directionalStrict above r i c = true := by
  cases above
  · exact testBit_principalLower r c i
  · exact (testBit_principalUpper r c i).trans (or_congr eq_comm Iff.rfl)

private theorem predecessorWithSelf_bound {n : Nat} (above : Bool) (r : Rows) (c : Fin n) :
    predecessorWithSelf above n r c < 2 ^ n := by
  cases above
  · exact principalLower_bound r c
  · exact principalUpper_bound r c

private theorem successorWithSelf_bit {n : Nat} (above : Bool) (r : Rows) (c i : Fin n) :
    (successorWithSelf above n r c).testBit i = true ↔
      c = i ∨ directionalStrict above r c i = true := by
  cases above
  · exact testBit_principalUpper r c i
  · exact (testBit_principalLower r c i).trans (or_congr eq_comm Iff.rfl)

private theorem successorWithSelf_bound {n : Nat} (above : Bool) (r : Rows) (c : Fin n) :
    successorWithSelf above n r c < 2 ^ n := by
  cases above
  · exact principalUpper_bound r c
  · exact principalLower_bound r c

private theorem descriptorOf_eq {above : Bool} {d : DownUpDescriptor} {opp prin : Nat}
    (ho : opp = oppositeMask above d) (hp : prin = principalMask above d) :
    descriptorOf above opp prin = d := by
  subst opp
  subst prin
  cases above <;> cases d <;> rfl

private theorem opposite_bound {above : Bool} {n : Nat} {r : Rows} {d : DownUpDescriptor}
    (valid : d.Admissible n r) : oppositeMask above d < 2 ^ n := by
  cases above
  · exact valid.1
  · exact valid.2.1

private theorem principal_bound {above : Bool} {n : Nat} {r : Rows} {d : DownUpDescriptor}
    (valid : d.Admissible n r) : principalMask above d < 2 ^ n := by
  cases above
  · exact valid.2.1
  · exact valid.1

def closedInDirection (above : Bool) (n : Nat) (r : Rows) (mask : Nat) : Bool :=
  if above then upperMaskCheck n r mask else lowerMaskCheck n r mask

private theorem closedInDirection_iff {above : Bool} {n : Nat} {r : Rows} {mask : Nat} :
    closedInDirection above n r mask = true ↔ ClosedMask above n r mask := by
  cases above
  · exact lowerMaskCheck_iff
  · exact upperMaskCheck_iff.trans
      ⟨fun closed i j lt jmem ↦ closed j i lt jmem,
       fun closed i j lt imem ↦ closed j i lt imem⟩

def eligibleMask (above : Bool) (n : Nat) (r : Rows) (anchor mark : Nat) : Nat :=
  extensionMask (fun i ↦ directionalStrict above r i mark && (i != anchor) &&
    !directionalStrict above r anchor i) n

private theorem eligibleMask_bit {n : Nat} (above : Bool) (r : Rows) (anchor mark i : Fin n) :
    (eligibleMask above n r anchor mark).testBit i = true ↔
      directionalStrict above r i mark = true ∧ i ≠ anchor ∧
        directionalStrict above r anchor i = false := by
  simp [eligibleMask, testBit_extensionMask, i.isLt, Fin.ext_iff, and_assoc]

def optionalMask (n eligible mandatory : Nat) : Nat :=
  extensionMask (fun i ↦ eligible.testBit i && !mandatory.testBit i) n

private theorem optionalMask_bit {n eligible mandatory : Nat} (i : Fin n) :
    (optionalMask n eligible mandatory).testBit i = true ↔
      eligible.testBit i = true ∧ mandatory.testBit i = false := by
  simp [optionalMask, testBit_extensionMask, i.isLt]

/-- The initial branch in the scanner rejects an older insertion which has a
beat witness on its opposite side in the middle order. -/
def olderOppositeBeat (above : Bool) (n : Nat) (r : Rows) (older : Fin n) : Bool :=
  if above then upperBeatWithin r (List.range n) older.val
  else lowerBeatWithin r (List.range n) older.val

structure DependentParameters (n : Nat) where
  above : Bool
  anchor : Fin n
  first : DownUpDescriptor
  second : DownUpDescriptor

def DependentParameters.fullRows {n : Nat} (p : DependentParameters n) (r : Rows) : Rows :=
  appendDownUp (n+1) (appendDownUp n r p.first) p.second

def olderOpposites {n : Nat} (above : Bool) (r : Rows) (anchor : Fin n) : List Nat :=
  (extensionSubmasks (predecessorMask above n r anchor) n).filter (closedInDirection above n r)

def newerOpposites {n : Nat} (above : Bool) (r : Rows) (anchor mark older : Fin n) : List Nat :=
  let mandatory := predecessorWithSelf above n r older
  let eligible := eligibleMask above n r anchor mark
  if faceSubset mandatory eligible then
    ((extensionSubmasks (optionalMask n eligible mandatory) n).map (mandatory ||| ·)).filter
      (closedInDirection above n r)
  else []

def dependentParametersAt {n : Nat} (r : Rows) (mark anchor : Fin n)
    (above rejectOpposite : Bool) : List (DependentParameters n) :=
  (olderOpposites above r anchor).flatMap fun firstOpposite ↦
    let first := descriptorOf above firstOpposite (successorWithSelf above n r anchor)
    let middle := appendDownUp n r first
    let older := Fin.last n
    if !directionalStrict above middle older mark.castSucc ||
        (rejectOpposite && olderOppositeBeat above (n+1) middle older) then []
    else
      (newerOpposites above middle anchor.castSucc mark.castSucc older).map fun secondOpposite ↦
        let second := descriptorOf above secondOpposite (successorWithSelf above (n+1) middle mark.castSucc)
        ⟨above, anchor, first, second⟩

/-- The default filters the older opposite-side beat exactly where the scanner
does. Setting `rejectOpposite` to false gives the submask enumeration alone. -/
def dependentParameters {n : Nat} (r : Rows) (mark : Fin n)
    (rejectOpposite : Bool := true) : List (DependentParameters n) :=
  ((List.finRange n).filter (· != mark)).flatMap fun anchor ↦
    [false, true].flatMap fun above ↦ dependentParametersAt r mark anchor above rejectOpposite

def dependentRows {n : Nat} (r : Rows) (mark : Fin n) (rejectOpposite : Bool := true) : List Rows :=
  (dependentParameters r mark rejectOpposite).map (·.fullRows r)

private theorem mem_olderOpposites_of_fits
    {above : Bool} {n : Nat} {r : Rows} {d e : DownUpDescriptor} {anchor mark : Fin n}
    (fit : FitsDependentMasks above r d e anchor mark) (valid : d.Admissible n r) :
    oppositeMask above d ∈ olderOpposites above r anchor := by
  have bound := opposite_bound (above := above) valid
  exact List.mem_filter.mpr ⟨mem_extensionSubmasks_iff.mpr
      ⟨bound, subset_mask_of_bits bound (fun i h ↦ by
        rw [predecessorMask_bit above r anchor i]
        exact fit.older_opposite i h)⟩,
    closedInDirection_iff.mpr fit.older_closed⟩

private theorem mem_newerOpposites_of_fits
    {above : Bool} {n : Nat} {r : Rows} {d e : DownUpDescriptor} {anchor mark : Fin n}
    (fit : FitsDependentMasks above r d e anchor mark)
    (valid : e.Admissible (n+1) (appendDownUp n r d)) :
    oppositeMask above e ∈ newerOpposites above (appendDownUp n r d) anchor.castSucc mark.castSucc (Fin.last n) := by
  let middle := appendDownUp n r d
  let actual := oppositeMask above e
  let mandatory := predecessorWithSelf above (n+1) middle (Fin.last n)
  let eligible := eligibleMask above (n+1) middle anchor.castSucc mark.castSucc
  have bound := opposite_bound (above := above) valid
  have mandatory_bound := predecessorWithSelf_bound above middle (Fin.last n)
  have required : faceSubset mandatory actual = true := subset_mask_of_bits mandatory_bound (fun i yes ↦
    fit.newer_mandatory i ((predecessorWithSelf_bit above middle (Fin.last n) i).mp yes))
  have allowed : faceSubset actual eligible = true := subset_mask_of_bits bound (fun i yes ↦
    (eligibleMask_bit above middle anchor.castSucc mark.castSucc i).mpr (fit.newer_eligible i yes))
  have mandatory_allowed : faceSubset mandatory eligible = true := faceSubset_iff.mpr (fun i yes ↦
    faceSubset_iff.mp allowed i (faceSubset_iff.mp required i yes))
  have extra_bound := Nat.xor_lt_two_pow bound mandatory_bound
  have extra_mem : actual ^^^ mandatory ∈ extensionSubmasks (optionalMask (n+1) eligible mandatory) (n+1) :=
    mem_extensionSubmasks_iff.mpr ⟨extra_bound, subset_mask_of_bits extra_bound (fun i yes ↦ by
      have ⟨present, optional⟩ := xor_is_extra required yes
      exact (optionalMask_bit i).mpr ⟨faceSubset_iff.mp allowed i present, optional⟩)⟩
  change actual ∈ if faceSubset mandatory eligible then
    ((extensionSubmasks (optionalMask (n+1) eligible mandatory) (n+1)).map
      (mandatory ||| ·)).filter (closedInDirection above (n+1) middle)
    else []
  rw [if_pos mandatory_allowed]
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨actual ^^^ mandatory, extra_mem, separate_required required⟩,
    closedInDirection_iff.mpr fit.newer_closed⟩

/-- Every pair of fitted descriptors occurs with its original anchor and
orientation. The guard premise is automatic when the early skip is disabled. -/
theorem mem_dependentParameters_of_fits
    {above : Bool} {n : Nat} {r : Rows} {d e : DownUpDescriptor} {anchor mark : Fin n}
    (fit : FitsDependentMasks above r d e anchor mark)
    (firstValid : d.Admissible n r) (secondValid : e.Admissible (n+1) (appendDownUp n r d))
    {rejectOpposite : Bool}
    (keep : rejectOpposite = true →
      olderOppositeBeat above (n+1) (appendDownUp n r d) (Fin.last n) = false) :
    ⟨above, anchor, d, e⟩ ∈ dependentParameters r mark rejectOpposite := by
  apply List.mem_flatMap.mpr
  refine ⟨anchor, List.mem_filter.mpr ⟨List.mem_finRange anchor, by simp [fit.anchor_ne_mark]⟩, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨above, by cases above <;> simp, ?_⟩
  unfold dependentParametersAt
  apply List.mem_flatMap.mpr
  refine ⟨oppositeMask above d, mem_olderOpposites_of_fits fit firstValid, ?_⟩
  have named_first : successorWithSelf above n r anchor = principalMask above d :=
    eq_mask_of_bits (successorWithSelf_bound above r anchor) (principal_bound firstValid)
      (fun i ↦ (successorWithSelf_bit above r anchor i).trans (fit.older_principal i).symm)
  rw [descriptorOf_eq rfl named_first]
  have gate : (rejectOpposite && olderOppositeBeat above (n+1) (appendDownUp n r d) (Fin.last n)) = false := by
    cases flag : rejectOpposite
    · rfl
    · simp [keep flag]
  simp only [fit.mark_in_older_away, Bool.not_true, gate, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  apply List.mem_map.mpr
  refine ⟨oppositeMask above e, mem_newerOpposites_of_fits fit secondValid, ?_⟩
  have named_second : successorWithSelf above (n+1) (appendDownUp n r d) mark.castSucc =
      principalMask above e :=
    eq_mask_of_bits (successorWithSelf_bound above _ _) (principal_bound secondValid)
      (fun i ↦ (successorWithSelf_bit above _ _ i).trans (fit.newer_principal i).symm)
  rw [descriptorOf_eq rfl named_second]

theorem mem_dependentRows_of_fits
    {above : Bool} {n : Nat} {r : Rows} {d e : DownUpDescriptor} {anchor mark : Fin n}
    (fit : FitsDependentMasks above r d e anchor mark)
    (firstValid : d.Admissible n r) (secondValid : e.Admissible (n+1) (appendDownUp n r d))
    {rejectOpposite : Bool}
    (keep : rejectOpposite = true →
      olderOppositeBeat above (n+1) (appendDownUp n r d) (Fin.last n) = false) :
    appendDownUp (n+1) (appendDownUp n r d) e ∈ dependentRows r mark rejectOpposite :=
  List.mem_map.mpr ⟨⟨above, anchor, d, e⟩,
    mem_dependentParameters_of_fits fit firstValid secondValid keep, rfl⟩

theorem mem_dependentRows_unfiltered_of_fits
    {above : Bool} {n : Nat} {r : Rows} {d e : DownUpDescriptor} {anchor mark : Fin n}
    (fit : FitsDependentMasks above r d e anchor mark)
    (firstValid : d.Admissible n r) (secondValid : e.Admissible (n+1) (appendDownUp n r d)) :
    appendDownUp (n+1) (appendDownUp n r d) e ∈ dependentRows r mark false :=
  mem_dependentRows_of_fits fit firstValid secondValid (fun impossible ↦ (Bool.false_ne_true impossible).elim)

#print axioms mem_dependentParameters_of_fits
#print axioms mem_dependentRows_of_fits
#print axioms mem_dependentRows_unfiltered_of_fits

end FiniteTopology.DependentBeatScanner