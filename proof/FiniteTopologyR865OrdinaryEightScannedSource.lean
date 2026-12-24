module

public import ThirteenOneBeatScannedActual
public import ThirteenElevenCoreIntermediateActual
public import ThirteenTenCoreIntermediateActual
public import ThirteenBeatCoreGrading
public import ThirteenTwinCanonicalActual

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight

open Topology ObstructionStructure
open ThirteenNoBeatLayout.OneBeatCore
open ThirteenElevenCore (ordinary_eight_depth_one_eleven_noBeat_seed)
open ThirteenTenCore (ordinary_eight_ten_noBeat_seed seedOrder)
open FiniteTopology.WeakTwoBlockDrop (deleteMarkOrderIso labelLE)

theorem actual_two_beat_source_in_scan (M : MarkedOrder.{0}) {target depth : Nat}
    (size : Nat.card M.Point = 13) (profile : MarkedOrder.HasAtlasProfile M 8 1 target depth)
    (nonbeat : ¬ (UpBeat M.mark ∨ DownBeat M.mark))
    (irreducible : NoSameColorBeat (fun z : M.Point => z = M.mark))
    (first : M.Point) (beat : UpBeat first ∨ DownBeat first)
    (second : {z : M.Point // z ≠ first}) (again : UpBeat second ∨ DownBeat second)
    (core : NoBeat {z : {z : M.Point // z ≠ first} // z ≠ second}) :
    ∃ row ∈ ThirteenElevenCore.Intermediate.models, ∃ mark : Fin 12, ∃ raw ∈ prunedMarkedRows row mark,
      ∃ ord : StrictOrder 13 raw, ∃ labels : CategoryOrder ord ≃o M.Point,
        labels mark.castSucc = M.mark ∧ labels (Fin.last 12) = first := by
  classical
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

theorem actual_three_beat_source_in_scan (M : MarkedOrder.{0}) {target depth : Nat}
    (size : Nat.card M.Point = 13) (profile : MarkedOrder.HasAtlasProfile M 8 1 target depth)
    (nonbeat : ¬ (UpBeat M.mark ∨ DownBeat M.mark))
    (irreducible : NoSameColorBeat (fun z : M.Point => z = M.mark))
    (first : M.Point) (beat : UpBeat first ∨ DownBeat first)
    (second : {z : M.Point // z ≠ first}) (again : UpBeat second ∨ DownBeat second)
    (third : {z : {z : M.Point // z ≠ first} // z ≠ second}) (lastBeat : UpBeat third ∨ DownBeat third)
    (core : NoBeat {z : {z : {z : M.Point // z ≠ first} // z ≠ second} // z ≠ third}) :
    ∃ row ∈ ThirteenTenCore.Intermediate.models, ∃ mark : Fin 12, ∃ raw ∈ prunedMarkedRows row mark,
      ∃ ord : StrictOrder 13 raw, ∃ labels : CategoryOrder ord ≃o M.Point,
        labels mark.castSucc = M.mark ∧ labels (Fin.last 12) = first := by
  classical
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

theorem profile_has_bounded_ordinary_chain (M : MarkedOrder.{0}) {target depth : Nat}
    (size : Nat.card M.Point = 13) (actual : MarkedOrder.HasAtlasProfile M 8 1 target depth) :
    ∃ k ≤ 3, BeatChainToNoBeat k M.Point := by
  classical
  obtain ⟨_,finite,connected,profiles⟩ := actual
  letI : Finite M.Point := finite
  letI : Fintype M.Point := Fintype.ofFinite M.Point
  have ends := MarkedOrder.WeakDeletionProfiles.holds profiles
  have reaches := (orderComponentCount_eq_one_iff_connected M.mark).mp connected
  obtain ⟨k,chain,bound⟩ := exists_eight_core_bounded_chain 13 M.Point size M.mark reaches ends.2.1.1
  exact ⟨k,by omega,chain⟩

theorem normalize_pruned_source_route (M : MarkedOrder.{0}) {target depth : Nat}
    (profile : MarkedOrder.HasAtlasProfile M 8 1 target depth)
    (nonbeat : ¬ (UpBeat M.mark ∨ DownBeat M.mark))
    (irred : NoSameColorBeat (fun z : M.Point => z = M.mark))
    {old raw : Rows} {mark : Fin 12}
    (scan : raw ∈ prunedMarkedRows old mark)
    (ord : StrictOrder 13 raw) (labels : CategoryOrder ord ≃o M.Point)
    (pinned : labels mark.castSucc = M.mark)
    (first : M.Point) (reduced : labels (Fin.last 12) = first) (beat : UpBeat first ∨ DownBeat first) :
    ∃ normalized ∈ prunedMarkedRows old mark, twinCanonicalRow old mark normalized ∧
      ∃ order : StrictOrder 13 normalized, ∃ newLabels : CategoryOrder order ≃o M.Point,
        newLabels mark.castSucc = M.mark := by
  classical
  have away : first ≠ M.mark := fun h => nonbeat (h ▸ beat)
  have anchored : BeatDominatedBy first M.mark := by
    rcases beat with ⟨w,edge,least⟩ | ⟨w,edge,greatest⟩
    · by_cases same : w = M.mark
      · subst w
        exact Or.inl ⟨edge,least⟩
      · exact ((noSameColorBeat_mark_iff M.mark).mp irred first w away same (Or.inl ⟨edge,least⟩)).elim
    · by_cases same : w = M.mark
      · subst w
        exact Or.inr ⟨edge,greatest⟩
      · exact ((noSameColorBeat_mark_iff M.mark).mp irred first w away same (Or.inr ⟨edge,greatest⟩)).elim
  obtain ⟨_,finite,_,profiles⟩ := profile
  letI : Finite M.Point := finite
  letI : Fintype M.Point := Fintype.ofFinite M.Point
  have data := MarkedOrder.WeakDeletionProfiles.holds profiles
  unfold prunedMarkedRows at scan
  dsimp only at scan
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp scan
  subst first
  let originalOrder : StrictOrder 12 old := ⟨by
    intro i
    simpa only [appendDownUp_old_old] using ord.irrefl i.castSucc, by
    intro i j k ij jk
    have lifted := ord.trans i.castSucc j.castSucc k.castSucc
    rw [appendDownUp_old_old,appendDownUp_old_old,appendDownUp_old_old] at lifted
    exact lifted ij jk⟩
  let before : CategoryOrder originalOrder ≃o {z : CategoryOrder ord // z ≠ Fin.last 12} :=
    deleteMarkOrderIso ord originalOrder (Fin.last 12) (by
      intro a b
      simp only [labelLE,Fin.succAbove_last_apply,Fin.castSucc_inj,appendDownUp_old_old])
  let base : CategoryOrder originalOrder ≃o {z : M.Point // z ≠ labels (Fin.last 12)} :=
    before.trans (complementOrderIso labels (Fin.last 12))
  have onMark : (base (show CategoryOrder originalOrder from mark)).val = M.mark := by
    change labels ((Fin.last 12).succAbove mark) = M.mark
    rw [Fin.succAbove_last_apply]
    exact pinned
  obtain ⟨normal,seen,ordered,checked,e,pinsAgain⟩ := ordered_relabel_retains_anchored_scan originalOrder mark base
    (onMark.symm ▸ data.1) (onMark.symm ▸ nonbeat) (onMark.symm ▸ irred) (onMark.symm ▸ anchored)
  exact ⟨normal,seen,ordered,checked,e,pinsAgain.trans onMark⟩

#print axioms actual_two_beat_source_in_scan
#print axioms actual_three_beat_source_in_scan
#print axioms profile_has_bounded_ordinary_chain
#print axioms normalize_pruned_source_route

end FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight
