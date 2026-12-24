module

public import ThirteenTenCoreIntermediate00Coverage
public import ThirteenTenCoreIntermediate01Coverage
public import ThirteenTenCoreIntermediate02Coverage
public import ThirteenTenCoreIntermediate03Coverage
public import ThirteenTenCoreIntermediate04Coverage
public import ThirteenTenCoreIntermediate05Coverage
public import ThirteenTenCoreIntermediate06Coverage
public import ThirteenTenCoreIntermediate07Coverage
public import ThirteenTenCoreIntermediate08Coverage
public import ThirteenTenCoreIntermediate09Coverage
public import ThirteenTenCoreIntermediate10Coverage
public import ThirteenTenCoreIntermediate11Coverage
public import ThirteenTenCoreIntermediate12Coverage
public import ThirteenTenCoreIntermediate13Coverage
public import ThirteenTenCoreThreeBeatCoordinates
public import ThirteenBeatAnchorPrunedActual

@[expose] public section

namespace ThirteenTenCore.Intermediate

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 32000

def origins : List Rows := [
  S00.origin,
  S01.origin,
  S02.origin,
  S03.origin,
  S04.origin,
  S05.origin,
  S06.origin,
  S07.origin,
  S08.origin,
  S09.origin,
  S10.origin,
  S11.origin,
  S12.origin,
  S13.origin
]

theorem origins_eq : origins = representatives.toList := by decide +kernel

theorem regrowth_in_models {r : Rows} (start : r ∈ representatives)
    {d : DownUpDescriptor} (known : d ∈ beatInsertionDescriptors 11 r)
    (ord : StrictOrder 12 (appendDownUp 11 r d)) :
    ∃ row ∈ models, ∃ model : StrictOrder 12 row,
      Nonempty (CategoryOrder ord ≃o CategoryOrder model) := by
  have found : r ∈ origins := by rw [origins_eq]; simpa using start
  simp only [origins,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact S00.in_known_models known ord
  · exact S01.in_known_models known ord
  · exact S02.in_known_models known ord
  · exact S03.in_known_models known ord
  · exact S04.in_known_models known ord
  · exact S05.in_known_models known ord
  · exact S06.in_known_models known ord
  · exact S07.in_known_models known ord
  · exact S08.in_known_models known ord
  · exact S09.in_known_models known ord
  · exact S10.in_known_models known ord
  · exact S11.in_known_models known ord
  · exact S12.in_known_models known ord
  · exact S13.in_known_models known ord

theorem actual_eight_seven_threeBeat_source_in_pruned_scans (M : MarkedOrder.{0})
    (size : Nat.card M.Point = 13) (profile : MarkedOrder.HasAtlasProfile M 8 1 7 1)
    (irreducible : NoSameColorBeat (fun z : M.Point => z = M.mark))
    (first : M.Point) (beat : UpBeat first ∨ DownBeat first)
    (second : {z : M.Point // z ≠ first}) (again : UpBeat second ∨ DownBeat second)
    (third : {z : {z : M.Point // z ≠ first} // z ≠ second}) (lastBeat : UpBeat third ∨ DownBeat third)
    (core : NoBeat {z : {z : {z : M.Point // z ≠ first} // z ≠ second} // z ≠ third}) :
    ∃ row ∈ models, ∃ mark : Fin 12, ∃ raw ∈ prunedMarkedRows row mark,
      ∃ ord : StrictOrder 13 raw, ∃ labels : CategoryOrder ord ≃o M.Point,
        labels mark.castSucc = M.mark ∧ labels (Fin.last 12) = first := by
  classical
  have nonbeat := marked_profile_eight_seven_mark_nonbeat M profile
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
  obtain ⟨prototype,listed,prototypeOrder,⟨iso⟩⟩ := FirstRegrowth.representative_of_first_regrowth
    (lowest.mem_beatInsertionDescriptors lastBeat) lowest.order
  let prototypeIso : CategoryOrder prototypeOrder ≃o R := by
    exact @OrderIso.trans (CategoryOrder prototypeOrder) (CategoryOrder lowest.order) R
      inferInstance inferInstance inferInstance
      (@OrderIso.symm (CategoryOrder lowest.order) (CategoryOrder prototypeOrder) inferInstance inferInstance iso) lowest.iso
  let middle := encodePinnedDownUp prototypeOrder second prototypeIso
  obtain ⟨row,known,model,⟨midIso⟩⟩ := regrowth_in_models listed (middle.mem_beatInsertionDescriptors again) middle.order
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

#print axioms regrowth_in_models
#print axioms actual_eight_seven_threeBeat_source_in_pruned_scans

end ThirteenTenCore.Intermediate