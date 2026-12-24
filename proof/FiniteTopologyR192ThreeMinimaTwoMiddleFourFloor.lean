module

public import FiniteTopologyR192OriginalPeakScreen
public import FiniteTopologyR192OriginalBeatInsertionDescriptorsAtDominator
public import FiniteTopologyR192RestoredFiveCoverAllOriginalTransport
public import FiniteTopologyR192OriginalHomologyTargetDenialsComplete
public import FiniteTopologyR490FloorCoreSoundness
public import FiniteTopologyLSWeakDeletionLevelLayouts
import all FiniteTopologyModernSharpDropProof
import all FiniteTopologyR192OriginalPeakScreen
import all FiniteTopologyOrderComponents
import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! An exhaustive row interface for the three-minimum, two-middle old core. -/

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Topology ObstructionStructure WeakDeletionLevelLayouts WeakDeletionMaskedBeat
open R490FloorChecks R192RestoredOldCovers R192RetainedAlignment
open private FiniteTopology.beatDeletion_ordinary_connected FiniteTopology.not_isolated_of_connected
  from FiniteTopologyModernSharpDropProof
open private FiniteTopology.comparability_paths_map from FiniteTopologyOrderComponents

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

open OneBeatOldPeaks

def markAccepted (seed : Rows) (mark : Fin 12) (desc : DownUpDescriptor) : Bool :=
  let r := appendDownUp 12 seed desc
  let up := upperMasks 13 r
  let down := lowerMasks 13 r
  !maskedWeak up down mark.castSucc ||
    maskedBeat up down (fullMask 13) mark.castSucc ||
    ExposedRowFour.survivorCheck 13 r mark.castSucc ||
    originalThreeColourHolds r mark.castSucc

/-- The scanner accepts a certified five-chart old core before evaluating
the possible attachments. Remaining weak marks with at least three old
peaks must pass a certified target obstruction. -/
def covered (seed : Rows) : Bool :=
  coreRejected 12 3 7 6 seed || originalOldCoverHolds seed ||
    (List.finRange 12).all fun mark =>
      !meetsPeakThreshold 3 seed mark || (beatInsertionDescriptorsAtDominator seed mark).all (markAccepted seed mark)
/-- A row-level coverage check forbids a three-chart survivor throughout
this pointed stratum. -/
theorem no_three_cover_of_checked_layouts
    (checked : (layouts 3 2 7).all covered = true)
    {P : Type*} [PartialOrder P] [Fintype P] {x y : P} (survives : x ≠ y)
    (connected : ∀ v : P, (comparabilitySetoid P).r v x)
    (point : IsWeakPoint x) (notBeat : ¬ (UpBeat x ∨ DownBeat x))
    (attachment : BeatDominatedBy y x)
    (before : HasOrdinaryCategory (WithLowerSet P) 6)
    (noBeat : NoBeat {z : P // z ≠ y})
    (nonmaximum : ¬ IsMax (⟨x,survives⟩ : {z : P // z ≠ y}))
    (peaks : letI : Fintype {z : P // z ≠ y} := Fintype.ofFinite _
      3 ≤ (maximaAbove (⟨x,survives⟩ : {z : P // z ≠ y})).card)
    (layers : letI : Fintype {z : P // z ≠ y} := Fintype.ofFinite _
      (minima {z : P // z ≠ y}).card = 3 ∧ (middle {z : P // z ≠ y}).card = 2 ∧
        (maxima {z : P // z ≠ y}).card = 7) :
    ¬ HasCategoricalOpenCover (WithLowerSet {z : P // z ≠ x}) 3 := by
  classical
  let Q := {z : P // z ≠ y}
  letI : Fintype Q := Fintype.ofFinite _
  let oldMark : Q := ⟨x,survives⟩
  have step : UpBeat y ∨ DownBeat y := by
    rcases attachment with ⟨above,minAbove⟩ | ⟨below,maxBelow⟩
    · exact Or.inl ⟨x,above,minAbove⟩
    · exact Or.inr ⟨x,below,maxBelow⟩
  obtain ⟨ordinary,base,reaches⟩ := beatDeletion_ordinary_connected x connected step before
  obtain ⟨u,ux⟩ := not_isMax_iff.mp nonmaximum
  letI : Nontrivial Q := ⟨⟨oldMark,u,ux.ne⟩⟩
  have noIso := not_isolated_of_connected base reaches
  obtain ⟨mins,mids,ma⟩ := layers
  obtain ⟨seed,listed,sorted,ord,⟨e⟩⟩ := covers_of_levels_sorted_minima noBeat noIso mins mids ma
  have reachesRows (v : CategoryOrder ord) :
      (comparabilitySetoid (CategoryOrder ord)).r v (e.symm base) := by
    have mapped := comparability_paths_map e.symm e.symm.monotone
      (show (comparabilitySetoid Q).r (e v) base from reaches (e v))
    simpa only [OrderIso.symm_apply_apply] using mapped
  have coreGood := coreValid ord (by decide : 0 < 6) sorted (count_of_iso ord e ma)
    ((noBeat_orderIso_iff e).mpr noBeat) _ reachesRows (ordinary.of_homeomorph (lowerSetHomeomorph e))
  have modelOrdinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) 6 :=
    ordinary.of_homeomorph (lowerSetHomeomorph e)
  have notSmall : originalOldCoverHolds seed = false := by
    apply Bool.eq_false_iff.mpr
    intro known
    exact modelOrdinary.2 5 (by decide)
      (cover_of_original_old_cover ord known)
  have sourceGate := List.all_eq_true.mp checked seed listed
  simp only [covered,coreGood,notSmall,Bool.false_or] at sourceGate
  let pin := encodePinnedDownUp ord y e
  let lab : CategoryOrder ord := e.symm oldMark
  let mark : Fin 12 := lab
  have chosen : (e lab).val = x := congrArg Subtype.val (e.apply_symm_apply oldMark)
  have pinOK : pin.descriptor.IsBeatInsertionWith seed mark := (pin.beatWitness_iff mark).mp
    (by simpa only [show (e (show CategoryOrder ord from mark)).val = x from chosen] using attachment)
  have descriptor : pin.descriptor ∈ beatInsertionDescriptorsAtDominator seed mark :=
    mem_beatInsertionDescriptorsAtDominator_of_compatible pin.admissible pinOK
  have above : meetsPeakThreshold 3 seed mark = true := by
    apply (meetsPeakThreshold_iff ord lab 3).mpr
    have actual : 3 ≤ (maximaAbove (e lab)).card := by
      simpa only [lab, OrderIso.apply_symm_apply] using peaks
    exact (maximaAbove_card_orderIso e lab).symm ▸ actual
  have accepted := List.all_eq_true.mp sourceGate mark (List.mem_finRange _)
  simp only [above,Bool.not_true,Bool.false_or] at accepted
  have tested := List.all_eq_true.mp accepted pin.descriptor descriptor
  let label : CategoryOrder pin.order := mark.castSucc
  have image : pin.iso label = x := (pin.old mark).trans chosen
  have localWeak := (isWeakPoint_orderIso_iff pin.iso label).mpr (image.symm ▸ point)
  have weakChecked := (greedyWeakCheck_iff pin.order List.nodup_range
    (fun _ h => List.mem_range.mp h) label.val).mpr ((weakWithin_iff_isWeakPoint pin.order label).mpr localWeak)
  have localNotBeat : ¬ (UpBeat label ∨ DownBeat label) := by
    intro beat
    apply notBeat
    rw [← image]
    rcases beat with ⟨q, strict, least⟩ | ⟨q, strict, greatest⟩
    · refine Or.inl ⟨pin.iso q, pin.iso.strictMono strict, fun z above => ?_⟩
      have preimage : label < pin.iso.symm z := by simpa using pin.iso.symm.strictMono above
      simpa using pin.iso.monotone (least (pin.iso.symm z) preimage)
    · refine Or.inr ⟨pin.iso q, pin.iso.strictMono strict, fun z below => ?_⟩
      have preimage : pin.iso.symm z < label := by simpa using pin.iso.symm.strictMono below
      simpa using pin.iso.monotone (greatest (pin.iso.symm z) preimage)
  have leafWeak : maskedWeak (upperMasks 13 (appendDownUp 12 seed pin.descriptor))
      (lowerMasks 13 (appendDownUp 12 seed pin.descriptor)) mark.castSucc = true :=
    (maskedWeak_iff pin.order label).mpr weakChecked
  have leafBeat : maskedBeat (upperMasks 13 (appendDownUp 12 seed pin.descriptor))
      (lowerMasks 13 (appendDownUp 12 seed pin.descriptor)) (fullMask 13) mark.castSucc = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [maskedBeat_eq,activePoints_fullMask] at h
    exact localNotBeat ((beatWithin_full_iff pin.order label).mp h)
  have verified :
      (ExposedRowFour.survivorCheck 13 (appendDownUp 12 seed pin.descriptor) label ||
        originalThreeColourHolds (appendDownUp 12 seed pin.descriptor) label) = true := by
    simpa only [markAccepted,leafWeak,leafBeat,Bool.not_true,Bool.false_or] using tested
  let deleteIso : {z : CategoryOrder pin.order // z ≠ label} ≃o {z : P // z ≠ x} :=
    ⟨pin.iso.toEquiv.subtypeEquiv (fun z => not_congr (by
      change (z = label) ↔ (pin.iso z = x)
      rw [← image,pin.iso.injective.eq_iff])), pin.iso.map_rel_iff'⟩
  intro after
  have markedTarget := after.of_homeomorph (lowerSetHomeomorph deleteIso)
  rcases Bool.or_eq_true_iff.mp verified with four | registered
  · exact ExposedRowFour.not_three_of_survivorCheck pin.order label four markedTarget
  · exact not_three_of_original_alignment all_original_homology_targets_deny pin.order label registered markedTarget
#print axioms no_three_cover_of_checked_layouts

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

