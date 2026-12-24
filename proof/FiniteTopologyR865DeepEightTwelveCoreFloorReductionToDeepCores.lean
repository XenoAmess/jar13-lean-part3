module

public import ThirteenShallowEightLowerTargetCoordinates
public import FiniteTopologyR865DeepEightTwelveCoreFloorAnchoredScan
public import FiniteTopologyDeepEightStrictDropTwelve
public import FiniteTopologyR865ShallowEightElevenCoreOrdinaryModelFloor
public import FiniteTopologyModernSharpDropProof
public meta import Batteries.Tactic.OpenPrivate
import all FiniteTopologyCategoryDepthSupport

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight

open Topology ObstructionStructure
open ThirteenNoBeatLayout.OneBeatCore
open private upBeat_iff_orderIso_apply downBeat_iff_orderIso_apply from FiniteTopologyCategoryDepthSupport

theorem eight_one_beat_source_regrows_at_mark (M : MarkedOrder.{0}) {sourceDepth target depth : Nat}
    (size : Nat.card M.Point = 13) (profile : MarkedOrder.HasAtlasProfile M 8 sourceDepth target depth)
    (nonbeat : ¬ (UpBeat M.mark ∨ DownBeat M.mark))
    (irreducible : NoSameColorBeat (fun z : M.Point => z = M.mark))
    (point : M.Point) (beat : UpBeat point ∨ DownBeat point)
    (core : NoBeat {z : M.Point // z ≠ point}) :
    ∃ r ∈ Normalized.validLayouts 8, ∃ ord : StrictOrder 12 r,
      ∃ labels : CategoryOrder ord ≃o {z : M.Point // z ≠ point},
        ∃ mark : Fin 12, (labels mark).val = M.mark ∧ BeatDominatedBy point (labels mark).val := by
  classical
  have distinct : point ≠ M.mark := fun h => nonbeat (h ▸ beat)
  obtain ⟨_,finite,connected,data⟩ := profile
  letI : Finite M.Point := finite
  letI : Fintype M.Point := Fintype.ofFinite M.Point
  have ends := MarkedOrder.WeakDeletionProfiles.holds data
  have reaches := (orderComponentCount_eq_one_iff_connected M.mark).mp connected
  obtain ⟨r,valid,ord,⟨labels⟩⟩ :=
    Normalized.source_has_normalized_beat_core size M.mark ends.1 nonbeat reaches ends.2.1.1 point beat core
  let mark : Fin 12 := labels.symm ⟨M.mark,distinct.symm⟩
  have matched : (labels mark).val = M.mark :=
    congrArg Subtype.val (labels.apply_symm_apply _)
  refine ⟨r,valid,ord,labels,mark,matched,?_⟩
  have anchor : BeatDominatedBy point M.mark := by
    rcases beat with ⟨other,edge,optimal⟩ | ⟨other,edge,optimal⟩
    · by_cases isMark : other = M.mark
      · subst other
        exact Or.inl ⟨edge,optimal⟩
      · exact ((noSameColorBeat_mark_iff M.mark).mp irreducible point other distinct isMark
          (Or.inl ⟨edge,optimal⟩)).elim
    · by_cases isMark : other = M.mark
      · subst other
        exact Or.inr ⟨edge,optimal⟩
      · exact ((noSameColorBeat_mark_iff M.mark).mp irreducible point other distinct isMark
          (Or.inr ⟨edge,optimal⟩)).elim
  exact matched.symm ▸ anchor

theorem eight_one_beat_source_over_canonical_core (M : MarkedOrder.{0}) {sourceDepth target depth : Nat}
    (size : Nat.card M.Point = 13) (profile : MarkedOrder.HasAtlasProfile M 8 sourceDepth target depth)
    (nonbeat : ¬ (UpBeat M.mark ∨ DownBeat M.mark))
    (irreducible : NoSameColorBeat (fun z : M.Point => z = M.mark))
    (point : M.Point) (beat : UpBeat point ∨ DownBeat point)
    (core : NoBeat {z : M.Point // z ≠ point}) :
    ∃ model ∈ Quotient.canonicalCores, ∃ coreOrder : StrictOrder 12 model,
      ∃ coreIso : CategoryOrder coreOrder ≃o {z : M.Point // z ≠ point}, ∃ mark : Fin 12,
      ∃ desc ∈ beatInsertionDescriptors 12 model, AnchoredAt desc model mark ∧
        ∃ ord : StrictOrder 13 (appendDownUp 12 model desc),
          ∃ labels : CategoryOrder ord ≃o M.Point,
            labels mark.castSucc = M.mark ∧ labels (Fin.last 12) = point := by
  classical
  obtain ⟨r,listed,ord,oldLabels,oldMark,pin,anchor⟩ :=
    eight_one_beat_source_regrows_at_mark M size profile nonbeat irreducible point beat core
  obtain ⟨_,finite,connected,ends⟩ := profile
  letI : Finite M.Point := finite
  letI : Fintype M.Point := Fintype.ofFinite M.Point
  let N := {z : M.Point // z ≠ point}
  letI : Fintype N := Fintype.ofFinite N
  have source := MarkedOrder.WeakDeletionProfiles.holds ends
  have reaches := (orderComponentCount_eq_one_iff_connected M.mark).mp connected
  have coreProfile := (orderCategoryDepthAt_iff_of_beatDeletion beat).mp source.2.1
  have ordEight := coreProfile.1.of_homeomorph (lowerSetHomeomorph oldLabels)
  have flags := ordinary_weak_one_beat_core_level_counts_add_five
    (by decide : 2 ≤ 8) size M.mark reaches source.2.1.1 source.1 nonbeat beat core
  change ((minima N).card = 2 ∧ (middle N).card = 1 ∧ (maxima N).card = 9) ∨
    ((minima N).card = 3 ∧ (middle N).card = 1 ∧ (maxima N).card = 8) ∨
    ((minima N).card = 2 ∧ (middle N).card = 2 ∧ (maxima N).card = 8) at flags
  have maxCount : (maxima N).card = 8 := by
    rcases flags with ⟨mins,mids,_⟩ | ⟨_,_,count⟩ | ⟨_,_,count⟩
    · exact (noBeat_two_minima_not_one_middle core mins mids).elim
    · exact count
    · exact count
  let maxEquiv : maxima (CategoryOrder ord) ≃ maxima N :=
    oldLabels.toEquiv.subtypeEquiv fun y => mem_maxima.trans (oldLabels.isMax_apply.symm.trans mem_maxima.symm)
  have eight : (maxima (CategoryOrder ord)).card = 8 := by
    rw [← Fintype.card_coe, Fintype.card_congr maxEquiv, Fintype.card_coe, maxCount]
  have noBeat : NoBeat (CategoryOrder ord) := by
    intro p
    constructor
    · rintro ⟨w,less,least⟩
      apply (core (oldLabels p)).1
      refine ⟨oldLabels w,oldLabels.strictMono less,fun q larger => ?_⟩
      have step := least (oldLabels.symm q) (by
        simpa only [OrderIso.symm_apply_apply] using oldLabels.symm.strictMono larger)
      simpa only [OrderIso.apply_symm_apply] using oldLabels.monotone step
    · rintro ⟨w,less,greatest⟩
      apply (core (oldLabels p)).2
      refine ⟨oldLabels w,oldLabels.strictMono less,fun q lower => ?_⟩
      have step := greatest (oldLabels.symm q) (by
        simpa only [OrderIso.symm_apply_apply] using oldLabels.symm.strictMono lower)
      simpa only [OrderIso.apply_symm_apply] using oldLabels.monotone step
  have passed := Screen.actual_normalized_core_is_retained listed ord ordEight noBeat eight
  obtain ⟨model,models,modelOrder,⟨relabel⟩⟩ := Quotient.core_model_of_retained passed ord
  let newLabels := relabel.symm.trans oldLabels
  let modelMark : Fin 12 := relabel oldMark
  have same (m : CategoryOrder ord) :
      newLabels (relabel m) = oldLabels m := congrArg oldLabels (relabel.symm_apply_apply m)
  have newMark : (newLabels (show CategoryOrder modelOrder from modelMark)).val = M.mark :=
    (congrArg Subtype.val (same oldMark)).trans pin
  let codes := encodePinnedDownUp modelOrder point newLabels
  have good := codes.mem_beatInsertionDescriptors beat
  have named : BeatDominatedBy point (newLabels (show CategoryOrder modelOrder from modelMark)).val :=
    newMark.symm ▸ (pin ▸ anchor)
  have checked := (pinned_beatWitness_iff codes modelMark).mp named
  exact ⟨model,models,modelOrder,newLabels,modelMark,codes.descriptor,good,checked,codes.order,codes.iso,
    (codes.old modelMark).trans newMark,codes.last⟩


private theorem deep_weak_of_fixed_row_profile {r : Rows} (ord : StrictOrder 13 r)
    (mark : Fin 13) {b j : Nat} (profile : HasAtlasProfile (ofRows ord mark) 8 2 b j) :
    IsWeakPoint (show CategoryOrder ord from mark) := by
  obtain ⟨_,_,_,h⟩ := profile
  exact (WeakDeletionProfiles.holds (M := ofRows ord mark)
    (finite := inferInstanceAs (Fintype (Fin 13))) (equal := inferInstanceAs (DecidableEq (Fin 13))) h).1

theorem deep_eight_one_beat_low_target_over_four_deep_cores (M : MarkedOrder.{0})
    [Finite M.Point] {b j : Nat} (size : Nat.card M.Point = 13) (small : b < 5)
    (profile : HasAtlasProfile M 8 2 b j)
    (point : M.Point) (beat : UpBeat point ∨ DownBeat point)
    (core : NoBeat {z : M.Point // z ≠ point}) :
    ∃ model ∈ deepCoreRows, ∃ coreOrder : StrictOrder 12 model,
      ∃ coreIso : CategoryOrder coreOrder ≃o {z : M.Point // z ≠ point}, ∃ mark : Fin 12,
      ∃ desc ∈ beatInsertionDescriptors 12 model, AnchoredAt desc model mark ∧
        ∃ ord : StrictOrder 13 (appendDownUp 12 model desc),
          ∃ labels : CategoryOrder ord ≃o M.Point,
            labels mark.castSucc = M.mark ∧ labels (Fin.last 12) = point := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite M.Point
  have drop : b < 8 := by omega
  have nonbeat := nonbeat_mark_of_strict_ordinary_drop M drop profile
  have irreducible := DeepEightStrictDrop.marked_irreducible_at_any_strict_drop M size drop profile
  obtain ⟨model, listed, coreOrder, coreIso, mark, desc, legal, anchor, ord, labels, pin, last⟩ :=
    eight_one_beat_source_over_canonical_core M size profile nonbeat irreducible point beat core
  by_cases h : model ∈ deepCoreRows
  · exact ⟨model, h, coreOrder, coreIso, mark, desc, legal, anchor, ord, labels, pin, last⟩
  · have known := known_scanned_core listed h
    let L := ofRows ord mark.castSucc
    letI : Finite L.Point := inferInstanceAs (Finite (Fin 13))
    have matched : labels.symm M.mark = L.mark := by
      rw [← pin]
      exact labels.symm_apply_apply (show CategoryOrder ord from mark.castSucc)
    have carried := HasAtlasProfile.of_orderIso (M := M) (N := L) labels.symm matched profile
    have weak := deep_weak_of_fixed_row_profile ord mark.castSucc carried
    have carriedNonbeat := nonbeat_mark_of_strict_ordinary_drop L drop carried
    have carriedIrreducible :=
      DeepEightStrictDrop.marked_irreducible_at_any_strict_drop L (Nat.card_fin _) drop carried
    have row := actual_anchored_row_in_scan coreOrder mark desc legal anchor ord weak carriedNonbeat carriedIrreducible
    exact (Nat.not_le_of_lt small (arbitrary_depth_floor_of_fixed_anchored_scan known row ord carried)).elim

#print axioms eight_one_beat_source_regrows_at_mark
#print axioms eight_one_beat_source_over_canonical_core
#print axioms deep_eight_one_beat_low_target_over_four_deep_cores

end FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight
