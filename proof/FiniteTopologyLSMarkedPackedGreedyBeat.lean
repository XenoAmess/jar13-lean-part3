module

public import FiniteTopologyLSMarkedThirteenElevenUpperPrefixFilter
public import Mathlib.Data.List.Find

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology StrictLinkRoster

def packedBeatSearch (neighbour : Nat → Nat) (live : List Nat) (active x : Nat) : Bool :=
  let adjacent := neighbour x
  let within := adjacent &&& active
  live.any fun y => adjacent.testBit y && faceSubset within (neighbour y ||| 2^y)

theorem packedBeatSearch_iff {neighbour : Nat → Nat} {relation : Nat → Nat → Bool}
    {live : List Nat} {x : Nat}
    (bit : ∀ y ∈ live, ∀ z ∈ live, (neighbour y).testBit z = relation y z)
    (present : x ∈ live) :
    packedBeatSearch neighbour live (idealMaskUnion live) x = true ↔
      ∃ y ∈ live, relation x y = true ∧
        ∀ z ∈ live, relation x z = true → y = z ∨ relation y z = true := by
  have isActive (z : Nat) : (idealMaskUnion live).testBit z = true ↔ z ∈ live := by
    rw [idealMaskUnion_testBit,List.any_eq_true]
    simp
  constructor
  · intro checked
    obtain ⟨y,available,both⟩ := List.any_eq_true.mp checked
    obtain ⟨near,dominates⟩ := Bool.and_eq_true_iff.mp both
    refine ⟨y,available,(bit x present y available).symm ▸ near,fun z current next => ?_⟩
    have inMask : ((neighbour x) &&& idealMaskUnion live).testBit z = true := by
      rw [Nat.testBit_and,bit x present z current,next,(isActive z).mpr current]
      rfl
    have carried := faceSubset_iff.mp dominates z inMask
    rw [Nat.testBit_or,bit y available z current,Nat.testBit_two_pow] at carried
    rcases Bool.or_eq_true_iff.mp carried with farther | same
    · exact Or.inr farther
    · exact Or.inl (of_decide_eq_true same)
  · rintro ⟨y,available,near,dominates⟩
    apply List.any_eq_true.mpr
    refine ⟨y,available,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
    · exact (bit x present y available).trans near
    · apply faceSubset_iff.mpr
      intro z inMask
      rw [Nat.testBit_and] at inMask
      obtain ⟨active,within⟩ := Bool.and_eq_true_iff.mp inMask
      have current := (isActive z).mp within
      have became := dominates z current ((bit x present z current).symm.trans active)
      rw [Nat.testBit_or,bit y available z current,Nat.testBit_two_pow]
      exact became.elim (fun equal => Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true equal))) fun farther =>
        Bool.or_eq_true_iff.mpr (Or.inl farther)

def packedBeatWithin (n : Nat) (r : Rows) (live : List Nat) (active x : Nat) : Bool :=
  packedBeatSearch (extensionAbove n r) live active x ||
    packedBeatSearch (extensionBelow n r) live active x

theorem packedBeatWithin_eq {n : Nat} {r : Rows} {live : List Nat} {x : Nat}
    (bound : ∀ i ∈ live, i < n) (present : x ∈ live) :
    packedBeatWithin n r live (idealMaskUnion live) x = beatWithin r live x := by
  have aboveBits (u : Nat) (_ : u ∈ live) (v : Nat) (hv : v ∈ live) :
      (extensionAbove n r u).testBit v = strict r u v := by
    unfold extensionAbove
    rw [Nat.testBit_mod_two_pow]
    simp [bound v hv,strict,row]
  have belowBits (u : Nat) (_ : u ∈ live) (v : Nat) (hv : v ∈ live) :
      (extensionBelow n r u).testBit v = strict r v u := by
    rw [extensionBelow,testBit_extensionMask]
    simp [bound v hv]
  apply Bool.eq_iff_iff.mpr
  unfold packedBeatWithin beatWithin
  simp only [Bool.or_eq_true_iff,packedBeatSearch_iff aboveBits present,
    packedBeatSearch_iff belowBits present,upperBeatWithin_iff,lowerBeatWithin_iff]
  simp only [eq_comm]

def packedGreedyBeatContraction (n : Nat) (r : Rows) : Nat → List Nat → Bool
  | 0, live => live.length == 1
  | fuel+1, live =>
    if live.length = 1 then true
    else
      let active := idealMaskUnion live
      match live.find? (packedBeatWithin n r live active) with
      | none => false
      | some vertex => packedGreedyBeatContraction n r fuel (live.erase vertex)

theorem packedGreedyBeatContraction_eq {n : Nat} {r : Rows} {fuel : Nat} {live : List Nat}
    (bound : ∀ i ∈ live, i < n) :
    packedGreedyBeatContraction n r fuel live = greedyBeatContraction r fuel live := by
  induction fuel generalizing live with
  | zero => rfl
  | succ fuel ih =>
    have equal : live.find? (packedBeatWithin n r live (idealMaskUnion live)) =
        live.find? (beatWithin r live) := List.find?_congr (fun _ => packedBeatWithin_eq bound)
    unfold packedGreedyBeatContraction greedyBeatContraction
    by_cases singleton : live.length = 1
    · simp [singleton]
    · simp only [singleton,ite_false,equal]
      cases found : live.find? (beatWithin r live)
      · rfl
      · exact ih (fun i reached => bound i (List.mem_of_mem_erase reached))

#print axioms packedBeatWithin_eq
#print axioms packedGreedyBeatContraction_eq


def packedElevenMaximalLinkTest (n : Nat) (base : Rows) (minima below : Nat) : Bool :=
  (below != 2^n-1) &&
    decide (3 ≤ minima+(if below = 0 then 1 else 0)) &&
    packedGreedyBeatContraction (n+1) (appendDownUp n base ⟨below,0⟩) (n+1) (List.range (n+1))

theorem packedElevenMaximalLinkTest_eq (n : Nat) (base : Rows) (minima below : Nat) :
    packedElevenMaximalLinkTest n base minima below = elevenMaximalLinkTest n base minima below := by
  unfold packedElevenMaximalLinkTest elevenMaximalLinkTest
  rw [packedGreedyBeatContraction_eq (fun _ => List.mem_range.mp)]

def checkElevenUpperCoverageFast (n : Nat) (base : Rows)
    (routes : List (ExtensionLabelRoute n)) : Bool :=
  let minima := minimalRows n base
  let covered := maximalRouteMasks routes
  let principal := idealMaskUnion (principalIdealMasks n base)
  (prefixIdealMasks base n).all fun below =>
    covered.testBit below || principal.testBit below || !packedElevenMaximalLinkTest n base minima below

theorem checkElevenUpperCoverageFast_eq {n : Nat} {base : Rows}
    {routes : List (ExtensionLabelRoute n)} :
    checkElevenUpperCoverageFast n base routes = checkElevenUpperCoveragePrefix n base routes := by
  simp only [checkElevenUpperCoverageFast,checkElevenUpperCoveragePrefix,packedElevenMaximalLinkTest_eq]

def checkIndexedElevenUpperSlotFast (n offset : Nat) (prior target : ExtensionBucketRoster)
    (routes : Array (List (ExtensionLabelRoute n))) (slot : Nat) : Bool :=
  match prior.get? (offset+slot) with
  | none => true
  | some base =>
    match routes[slot]? with
    | none => false
    | some evidence =>
      checkElevenUpperCoverageFast n base evidence && checkIndexedRouteLabels n base target evidence

theorem checkIndexedElevenUpperSlotFast_sound {n offset slot : Nat} {prior target : ExtensionBucketRoster}
    {routes : Array (List (ExtensionLabelRoute n))}
    (checked : checkIndexedElevenUpperSlotFast n offset prior target routes slot = true) :
    checkIndexedElevenUpperSlot n offset prior target routes slot = true := by
  apply checkIndexedElevenUpperSlotPrefix_sound
  unfold checkIndexedElevenUpperSlotFast at checked
  unfold checkIndexedElevenUpperSlotPrefix
  cases row : prior.get? (offset+slot) with
  | none => simp
  | some base =>
    simp only [row] at checked
    cases recorded : routes[slot]? with
    | none => simp [recorded] at checked
    | some evidence =>
      simp only [recorded,checkElevenUpperCoverageFast_eq] at checked
      exact checked

#print axioms checkIndexedElevenUpperSlotFast_sound

end FiniteTopology.MarkedOrder.ThirteenOneSide
