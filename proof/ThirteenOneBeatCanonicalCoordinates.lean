module

public import ThirteenOneBeatCanonicalCoreBank

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology Topology ObstructionStructure

theorem actual_eight_seven_over_a_canonical_twelve_core (M : MarkedOrder.{0})
    (size : Nat.card M.Point = 13) (profile : MarkedOrder.HasAtlasProfile M 8 1 7 1)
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
    actual_eight_seven_oneBeat_source_regrows_at_mark M size profile irreducible point beat core
  have nonbeat := marked_profile_eight_seven_mark_nonbeat M profile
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

#print axioms actual_eight_seven_over_a_canonical_twelve_core

end ThirteenNoBeatLayout.OneBeatCore
