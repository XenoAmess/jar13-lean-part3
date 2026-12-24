module

public import FiniteTopologyLSWeakTwoHighDepthRiseInsertionFold
public import FiniteTopologyR865ExceptionalTenOldDominator

@[expose] public section

namespace FiniteTopology.R865ExceptionalTenUnpadded
open Topology HighDepthRiseInsertion ThirteenExceptionalTenCoreMarkCheck

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def exceptionalRow : Rows := [896,1008,1008,1008,0,896,896,0,0,0]


def candidate (a b : Nat) : Bool :=
  let row := appendDownUp 10 exceptionalRow ⟨a,b⟩
  (insertionCrossCheck 10 exceptionalRow a b &&
     (greedyWeakCheck row (List.range 11) 10 && orderCheck 11 row)) &&
    !beatWithin row (List.range 11) 10

def disposition (a b : Nat) : Bool :=
  foldCheck 10 exceptionalRow ⟨a,b⟩ ||
    hasOldDominator 10 (appendDownUp 10 exceptionalRow ⟨a,b⟩)

def upperMasks : List Nat :=
  (List.range 1024).filter (insertionUpperMaskCheck 10 exceptionalRow)

def window (index : Nat) : Bool :=
  (List.range' (32*index) 32).all fun a =>
    !insertionLowerMaskCheck 10 exceptionalRow a ||
      upperMasks.all fun b => !candidate a b || disposition a b

theorem checked_candidate_of_existing_window {a b : Nat}
    (validLower : insertionLowerMaskCheck 10 exceptionalRow a = true)
    (validUpper : b ∈ upperMasks)
    (validCandidate : candidate a b = true)
    (checked : window (a/32) = true) : disposition a b = true := by
  have placed : a ∈ List.range' (32 * (a/32)) 32 := by
    apply List.mem_range'.mpr
    refine ⟨a%32,Nat.mod_lt _ (by decide),?_⟩
    simpa [Nat.add_comm] using (Nat.mod_add_div a 32).symm
  have checkedA := List.all_eq_true.mp checked a placed
  rcases Bool.or_eq_true_iff.mp checkedA with impossible | upper
  · simp [validLower] at impossible
  · have checkedB := List.all_eq_true.mp upper b validUpper
    rcases Bool.or_eq_true_iff.mp checkedB with impossible | value
    · simp [validCandidate] at impossible
    · exact value

theorem checked_pinned_candidate
    {P : Type*} [PartialOrder P] {x : P}
    {order : StrictOrder 10 exceptionalRow}
    {labels : CategoryOrder order ≃o {z : P // z ≠ x}}
    (pin : PinnedDownUp order x labels)
    (weak : IsWeakPoint x) (nonBeat : ¬ (UpBeat x ∨ DownBeat x))
    (verified : ∀ k : Fin 32, window k.val = true) :
    disposition pin.descriptor.below pin.descriptor.above = true := by
  have marked := pin.mem_nonBeatWeakInsertionDescriptors weak nonBeat
  obtain ⟨allWeak, strictMark⟩ := List.mem_filter.mp marked
  obtain ⟨a, low, group⟩ := List.mem_flatMap.mp allWeak
  obtain ⟨b, high, same⟩ := List.mem_map.mp group
  obtain ⟨width, keepsLower⟩ := List.mem_filter.mp low
  obtain ⟨upperEntry, conditioned⟩ := List.mem_filter.mp high
  have aWidth : a < 1024 := List.mem_range.mp width
  have windowIndex : a/32 < 32 := by omega
  have pinValid : candidate a b = true := by
    unfold candidate
    try dsimp only
    apply Bool.and_eq_true_iff.mpr
    exact ⟨conditioned, by simpa only [same] using strictMark⟩
  have checked := checked_candidate_of_existing_window keepsLower upperEntry pinValid
    (verified ⟨a/32,windowIndex⟩)
  simpa only [← same] using checked

theorem exclusion_of_checked_windows
    {P : Type*} [PartialOrder P] [Finite P] [DecidableEq P] {x : P}
    {order : StrictOrder 10 exceptionalRow}
    (labels : CategoryOrder order ≃o {z : P // z ≠ x})
    (weak : IsWeakPoint x)
    (sourceCover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (absent : ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2)
    (verified : ∀ k : Fin 32, window k.val = true) : False := by
  have nonBeat : ¬ (UpBeat x ∨ DownBeat x) := by
    intro beat
    obtain ⟨equiv⟩ := beatDeletion_lowerSubdivision_homotopyEquiv beat 1
    exact absent (sourceCover.of_homotopyEquiv equiv.symm)
  have seedNoBeat : NoBeat (CategoryOrder order) :=
    noBeatCheck_sound order (by decide +kernel)
  have afterNoBeat := (noBeat_orderIso_iff labels).mp seedNoBeat
  have rigid (y d : P) (different : x ≠ y) (dominator : BeatDominatedBy y d) : d = x := by
    by_contra stays
    have stillBeat := (dominator.restrict (S := fun z => z ≠ x) different.symm stays).isBeat
    exact stillBeat.elim (afterNoBeat ⟨y,different.symm⟩).1 (afterNoBeat ⟨y,different.symm⟩).2
  let pin := encodePinnedDownUp order x labels
  have checked := checked_pinned_candidate pin weak nonBeat verified
  rcases Bool.or_eq_true_iff.mp checked with fold | old
  · exact fold_check_contradicts_cover_loss pin sourceCover absent fold
  · exact Bool.noConfusion ((old_dominator_false pin rigid).symm.trans old)

#print axioms checked_pinned_candidate
#print axioms exclusion_of_checked_windows

end FiniteTopology.R865ExceptionalTenUnpadded
