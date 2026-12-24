module

public import ThirteenOneBeatScannedActual
public import ThirteenElevenCoreIntermediateActual
public import ThirteenTenCoreIntermediateActual
public import ThirteenBeatCoreGrading

@[expose] public section

namespace ThirteenShallowEightLowerTargets

open FiniteTopology Topology ObstructionStructure
open ThirteenNoBeatLayout.OneBeatCore
open ThirteenElevenCore (ordinary_eight_depth_one_eleven_noBeat_seed)
open ThirteenTenCore (ordinary_eight_ten_noBeat_seed seedOrder)

theorem mark_nonbeat_of_lower_profile (M : MarkedOrder.{0}) (target : Nat) (targetLower : target < 8)
    (profile : MarkedOrder.HasAtlasProfile M 8 1 target 1) :
    ¬ (UpBeat M.mark ∨ DownBeat M.mark) := by
  classical
  intro beat
  obtain ⟨_,finite,_,h⟩ := profile
  letI : Finite M.Point := finite
  letI : Fintype M.Point := Fintype.ofFinite M.Point
  have ends := MarkedOrder.WeakDeletionProfiles.holds h
  have same := (orderCategoryDepthAt_iff_of_beatDeletion beat).mp ends.2.1
  exact same.1.2 target targetLower ends.2.2.1.1

theorem one_beat_source_regrows_at_mark (M : MarkedOrder.{0}) (target : Nat) (targetLower : target < 8)
    (size : Nat.card M.Point = 13) (profile : MarkedOrder.HasAtlasProfile M 8 1 target 1)
    (irreducible : NoSameColorBeat (fun z : M.Point => z = M.mark))
    (point : M.Point) (beat : UpBeat point ∨ DownBeat point)
    (core : NoBeat {z : M.Point // z ≠ point}) :
    ∃ r ∈ Normalized.validLayouts 8, ∃ ord : StrictOrder 12 r,
      ∃ labels : CategoryOrder ord ≃o {z : M.Point // z ≠ point},
        ∃ mark : Fin 12, (labels mark).val = M.mark ∧ BeatDominatedBy point (labels mark).val := by
  classical
  have nonbeat := mark_nonbeat_of_lower_profile M target targetLower profile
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

theorem one_beat_source_over_canonical_core (M : MarkedOrder.{0}) (target : Nat) (targetLower : target < 8)
    (size : Nat.card M.Point = 13) (profile : MarkedOrder.HasAtlasProfile M 8 1 target 1)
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
    one_beat_source_regrows_at_mark M target targetLower size profile irreducible point beat core
  have nonbeat := mark_nonbeat_of_lower_profile M target targetLower profile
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

theorem lower_profile_rules_out_deep_beat_core (M : MarkedOrder.{0}) (target : Nat)
    (profile : MarkedOrder.HasAtlasProfile M 8 1 target 1)
    {point : M.Point} (beat : UpBeat point ∨ DownBeat point)
    {r : Rows} (coreOrder : StrictOrder 12 r)
    (coreIso : CategoryOrder coreOrder ≃o {z : M.Point // z ≠ point}) :
    r ∉ deepCoreRows := by
  classical
  intro inside
  obtain ⟨_,finite,_,ends⟩ := profile
  letI : Finite M.Point := finite
  letI : Fintype M.Point := Fintype.ofFinite M.Point
  have claim := MarkedOrder.WeakDeletionProfiles.holds ends
  have inherited := (orderCategoryDepthAt_iff_of_beatDeletion beat).mp claim.2.1
  obtain ⟨_,_,stable,depth⟩ := inherited
  have current := Nat.find_spec stable.1
  change Nat.find stable.1 = 1 at depth
  rw [depth] at current
  exact deep_core_no_first coreOrder inside
    (current.1.of_homeomorph (lowerSetHomeomorph (iteratedSubdivision_congr coreIso 1)))

private theorem transferMarkedIrreducibility {A B : Type*} [PartialOrder A] [PartialOrder B]
    (e : A ≃o B) {a : A} {b : B} (matched : e a = b)
    (irreducible : NoSameColorBeat (· = b)) : NoSameColorBeat (· = a) := by
  apply (noSameColorBeat_mark_iff a).mpr
  intro y d away other dominated
  have yaway : e y ≠ b := fun bad => away (e.injective (bad.trans matched.symm))
  have daway : e d ≠ b := fun bad => other (e.injective (bad.trans matched.symm))
  apply (noSameColorBeat_mark_iff b).mp irreducible (e y) (e d) yaway daway
  rcases dominated with ⟨less,least⟩ | ⟨less,greatest⟩
  · refine Or.inl ⟨e.strictMono less,fun z higher => ?_⟩
    have step := least (e.symm z) (by simpa only [OrderIso.symm_apply_apply] using e.symm.strictMono higher)
    simpa only [OrderIso.apply_symm_apply] using e.monotone step
  · refine Or.inr ⟨e.strictMono less,fun z lower => ?_⟩
    have step := greatest (e.symm z) (by simpa only [OrderIso.symm_apply_apply] using e.symm.strictMono lower)
    simpa only [OrderIso.apply_symm_apply] using e.monotone step

private theorem weak_of_row_profile {r : Rows} {target : Nat} (ord : StrictOrder 13 r) (mark : Fin 13)
    (profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord mark) 8 1 target 1) :
    IsWeakPoint (show CategoryOrder ord from mark) := by
  obtain ⟨_,_,_,h⟩ := profile
  exact (MarkedOrder.WeakDeletionProfiles.holds (M := MarkedOrder.ofRows ord mark)
    (finite := inferInstanceAs (Fintype (Fin 13))) (equal := inferInstanceAs (DecidableEq (Fin 13))) h).1
theorem actual_one_beat_lower_profile_in_scan (M : MarkedOrder.{0}) (target : Nat) (targetLower : target < 8)
    (size : Nat.card M.Point = 13) (profile : MarkedOrder.HasAtlasProfile M 8 1 target 1)
    (irreducible : NoSameColorBeat (fun z : M.Point => z = M.mark))
    (point : M.Point) (beat : UpBeat point ∨ DownBeat point)
    (core : NoBeat {z : M.Point // z ≠ point}) :
    ∃ raw model : Rows, model ∈ Quotient.canonicalCores ∧ model ∉ deepCoreRows ∧
      ∃ mark : Fin 12, raw ∈ scannedMarkedRows model mark ∧
        ∃ ord : StrictOrder 13 raw, ∃ labels : CategoryOrder ord ≃o M.Point,
          labels mark.castSucc = M.mark := by
  classical
  obtain ⟨model,listed,coreOrder,coreIso,mark,desc,legal,anchored,ord,labels,pin,_⟩ :=
    one_beat_source_over_canonical_core M target targetLower size profile irreducible point beat core
  let L := MarkedOrder.ofRows ord mark.castSucc
  letI : Finite L.Point := inferInstanceAs (Finite (Fin 13))
  have matched : labels.symm M.mark = L.mark := by
    rw [← pin]
    exact labels.symm_apply_apply (show CategoryOrder ord from mark.castSucc)
  have localProfile := MarkedOrder.HasAtlasProfile.of_orderIso (M := M) (N := L) labels.symm matched profile
  refine ⟨appendDownUp 12 model desc,model,listed,
    lower_profile_rules_out_deep_beat_core M target profile beat coreOrder coreIso,mark,?_,ord,labels,pin⟩
  exact actual_anchored_row_in_scan coreOrder mark desc legal anchored ord (weak_of_row_profile ord mark.castSucc localProfile)
    (mark_nonbeat_of_lower_profile L target targetLower localProfile)
    (transferMarkedIrreducibility labels pin irreducible)

theorem actual_two_beat_lower_profile_in_scan (M : MarkedOrder.{0}) (target : Nat) (targetLower : target < 8)
    (size : Nat.card M.Point = 13) (profile : MarkedOrder.HasAtlasProfile M 8 1 target 1)
    (irreducible : NoSameColorBeat (fun z : M.Point => z = M.mark))
    (first : M.Point) (beat : UpBeat first ∨ DownBeat first)
    (second : {z : M.Point // z ≠ first}) (again : UpBeat second ∨ DownBeat second)
    (core : NoBeat {z : {z : M.Point // z ≠ first} // z ≠ second}) :
    ∃ row ∈ ThirteenElevenCore.Intermediate.models, ∃ mark : Fin 12, ∃ raw ∈ prunedMarkedRows row mark,
      ∃ ord : StrictOrder 13 raw, ∃ labels : CategoryOrder ord ≃o M.Point,
        labels mark.castSucc = M.mark ∧ labels (Fin.last 12) = first := by
  classical
  have nonbeat := mark_nonbeat_of_lower_profile M target targetLower profile
  have survives : M.mark ≠ first := fun h => nonbeat (h.symm ▸ beat)
  have anchored : BeatDominatedBy first M.mark := by
    rcases beat with ⟨d,edge,least⟩ | ⟨d,edge,greatest⟩
    · by_cases h : d = M.mark
      · subst d
        exact Or.inl ⟨edge,least⟩
      · exact ((noSameColorBeat_mark_iff M.mark).mp irreducible first d survives.symm h
          (Or.inl ⟨edge,least⟩)).elim
    · by_cases h : d = M.mark
      · subst d
        exact Or.inr ⟨edge,greatest⟩
      · exact ((noSameColorBeat_mark_iff M.mark).mp irreducible first d survives.symm h
          (Or.inr ⟨edge,greatest⟩)).elim
  obtain ⟨_, finite, connected, ends⟩ := profile
  letI : Finite M.Point := finite
  letI : Fintype M.Point := Fintype.ofFinite M.Point
  let Q := {z : M.Point // z ≠ first}
  let R := {z : Q // z ≠ second}
  have data := MarkedOrder.WeakDeletionProfiles.holds ends
  have paths := (orderComponentCount_eq_one_iff_connected M.mark).mp connected
  obtain ⟨_,baseQ,reachQ⟩ := beatDeletion_ordinary_connected M.mark paths beat data.2.1.1
  have qProfile := (orderCategoryDepthAt_iff_of_beatDeletion beat).mp data.2.1
  obtain ⟨_,baseR,reachR⟩ := beatDeletion_ordinary_connected baseQ reachQ again qProfile.1
  have rProfile := (orderCategoryDepthAt_iff_of_beatDeletion again).mp qProfile
  have sizeQ : Nat.card Q + 1 = Nat.card M.Point := deletedCard_add_one first
  have sizeR : Nat.card R + 1 = Nat.card Q := deletedCard_add_one second
  have coreSize : Nat.card R = 11 := by omega
  obtain ⟨r,lo,hi,seed,⟨baseIso⟩⟩ :=
    ordinary_eight_depth_one_eleven_noBeat_seed baseR reachR core coreSize rProfile
  let middle := encodePinnedDownUp seed second baseIso
  obtain ⟨row,listed,repOrder,⟨iso⟩⟩ := ThirteenElevenCore.Intermediate.regrowth_in_models lo hi
    (middle.mem_beatInsertionDescriptors again) middle.order
  let rowIso : CategoryOrder repOrder ≃o Q := by
    exact @OrderIso.trans (CategoryOrder repOrder) (CategoryOrder middle.order) Q
      inferInstance inferInstance inferInstance
      (@OrderIso.symm (CategoryOrder middle.order) (CategoryOrder repOrder) inferInstance inferInstance iso) middle.iso
  let added := encodePinnedDownUp repOrder first rowIso
  let mark : Fin 12 := rowIso.symm ⟨M.mark,survives⟩
  have located : (rowIso (show CategoryOrder repOrder from mark)).val = M.mark :=
    congrArg Subtype.val (rowIso.apply_symm_apply _)
  have appears := encoded_exact_source_in_pruned_scan added mark (located.symm ▸ data.1)
    (located.symm ▸ nonbeat) (located.symm ▸ irreducible) (located.symm ▸ anchored)
  exact ⟨row,listed,mark,appendDownUp 12 row added.descriptor,appears,
    added.order,added.iso,(added.old mark).trans located,added.last⟩

theorem actual_three_beat_lower_profile_in_scan (M : MarkedOrder.{0}) (target : Nat) (targetLower : target < 8)
    (size : Nat.card M.Point = 13) (profile : MarkedOrder.HasAtlasProfile M 8 1 target 1)
    (irreducible : NoSameColorBeat (fun z : M.Point => z = M.mark))
    (first : M.Point) (beat : UpBeat first ∨ DownBeat first)
    (second : {z : M.Point // z ≠ first}) (again : UpBeat second ∨ DownBeat second)
    (third : {z : {z : M.Point // z ≠ first} // z ≠ second}) (lastBeat : UpBeat third ∨ DownBeat third)
    (core : NoBeat {z : {z : {z : M.Point // z ≠ first} // z ≠ second} // z ≠ third}) :
    ∃ row ∈ ThirteenTenCore.Intermediate.models, ∃ mark : Fin 12, ∃ raw ∈ prunedMarkedRows row mark,
      ∃ ord : StrictOrder 13 raw, ∃ labels : CategoryOrder ord ≃o M.Point,
        labels mark.castSucc = M.mark ∧ labels (Fin.last 12) = first := by
  classical
  have nonbeat := mark_nonbeat_of_lower_profile M target targetLower profile
  have survives : M.mark ≠ first := fun h => nonbeat (h.symm ▸ beat)
  have anchored : BeatDominatedBy first M.mark := by
    rcases beat with ⟨d,edge,least⟩ | ⟨d,edge,greatest⟩
    · by_cases h : d = M.mark
      · subst d
        exact Or.inl ⟨edge,least⟩
      · exact ((noSameColorBeat_mark_iff M.mark).mp irreducible first d survives.symm h
          (Or.inl ⟨edge,least⟩)).elim
    · by_cases h : d = M.mark
      · subst d
        exact Or.inr ⟨edge,greatest⟩
      · exact ((noSameColorBeat_mark_iff M.mark).mp irreducible first d survives.symm h
          (Or.inr ⟨edge,greatest⟩)).elim
  obtain ⟨_,finite,connected,endpoints⟩ := profile
  letI : Finite M.Point := finite
  letI : Fintype M.Point := Fintype.ofFinite M.Point
  let Q := {z : M.Point // z ≠ first}
  let R := {z : Q // z ≠ second}
  let S := {z : R // z ≠ third}
  have data := MarkedOrder.WeakDeletionProfiles.holds endpoints
  have paths := (orderComponentCount_eq_one_iff_connected M.mark).mp connected
  obtain ⟨ordQ,baseQ,reachQ⟩ := beatDeletion_ordinary_connected M.mark paths beat data.2.1.1
  obtain ⟨ordR,baseR,reachR⟩ := beatDeletion_ordinary_connected baseQ reachQ again ordQ
  obtain ⟨ordS,baseS,reachS⟩ := beatDeletion_ordinary_connected baseR reachR lastBeat ordR
  have sizeQ : Nat.card Q + 1 = Nat.card M.Point := deletedCard_add_one first
  have sizeR : Nat.card R + 1 = Nat.card Q := deletedCard_add_one second
  have sizeS : Nat.card S + 1 = Nat.card R := deletedCard_add_one third
  have actualSize : Nat.card S = 10 := by omega
  obtain ⟨coreIso⟩ := ordinary_eight_ten_noBeat_seed baseS reachS core actualSize ordS
  let lowest := encodePinnedDownUp seedOrder third coreIso
  obtain ⟨prototype,listed,prototypeOrder,⟨iso⟩⟩ := ThirteenTenCore.FirstRegrowth.representative_of_first_regrowth
    (lowest.mem_beatInsertionDescriptors lastBeat) lowest.order
  let prototypeIso : CategoryOrder prototypeOrder ≃o R := by
    exact @OrderIso.trans (CategoryOrder prototypeOrder) (CategoryOrder lowest.order) R
      inferInstance inferInstance inferInstance
      (@OrderIso.symm (CategoryOrder lowest.order) (CategoryOrder prototypeOrder) inferInstance inferInstance iso) lowest.iso
  let middle := encodePinnedDownUp prototypeOrder second prototypeIso
  obtain ⟨row,known,model,⟨midIso⟩⟩ := ThirteenTenCore.Intermediate.regrowth_in_models listed (middle.mem_beatInsertionDescriptors again) middle.order
  let oldIso : CategoryOrder model ≃o Q := by
    exact @OrderIso.trans (CategoryOrder model) (CategoryOrder middle.order) Q
      inferInstance inferInstance inferInstance
      (@OrderIso.symm (CategoryOrder middle.order) (CategoryOrder model) inferInstance inferInstance midIso) middle.iso
  let added := encodePinnedDownUp model first oldIso
  let mark : Fin 12 := oldIso.symm ⟨M.mark,survives⟩
  have located : (oldIso (show CategoryOrder model from mark)).val = M.mark :=
    congrArg Subtype.val (oldIso.apply_symm_apply _)
  have appears := encoded_exact_source_in_pruned_scan added mark (located.symm ▸ data.1)
    (located.symm ▸ nonbeat) (located.symm ▸ irreducible) (located.symm ▸ anchored)
  exact ⟨row,known,mark,appendDownUp 12 row added.descriptor,appears,
    added.order,added.iso,(added.old mark).trans located,added.last⟩

theorem lower_profile_has_bounded_ordinary_chain (M : MarkedOrder.{0}) {target : Nat}
    (size : Nat.card M.Point = 13) (actual : MarkedOrder.HasAtlasProfile M 8 1 target 1) :
    ∃ k ≤ 3, BeatChainToNoBeat k M.Point := by
  classical
  obtain ⟨_,finite,connected,profiles⟩ := actual
  letI : Finite M.Point := finite
  letI : Fintype M.Point := Fintype.ofFinite M.Point
  have ends := MarkedOrder.WeakDeletionProfiles.holds profiles
  have reaches := (orderComponentCount_eq_one_iff_connected M.mark).mp connected
  obtain ⟨k,chain,bound⟩ := exists_eight_core_bounded_chain 13 M.Point size M.mark reaches ends.2.1.1
  exact ⟨k,by omega,chain⟩

#print axioms lower_profile_has_bounded_ordinary_chain
#print axioms actual_one_beat_lower_profile_in_scan
#print axioms actual_two_beat_lower_profile_in_scan
#print axioms actual_three_beat_lower_profile_in_scan

end ThirteenShallowEightLowerTargets
