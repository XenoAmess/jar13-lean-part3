module

public import ThirteenElevenCoreIntermediate00Coverage
public import ThirteenElevenCoreIntermediate01Coverage
public import ThirteenElevenCoreIntermediate02Coverage
public import ThirteenElevenCoreTwoBeatCoordinates
public import ThirteenBeatAnchorPrunedActual
public meta import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace ThirteenElevenCore.Intermediate

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

theorem regrowth_in_models {r : Nat} (lo : 2 ≤ r) (hi : r ≤ 4)
    {d : DownUpDescriptor} (known : d ∈ beatInsertionDescriptors 11 (seedRows r))
    (ord : StrictOrder 12 (appendDownUp 11 (seedRows r) d)) :
    ∃ row ∈ models, ∃ model : StrictOrder 12 row,
      Nonempty (CategoryOrder ord ≃o CategoryOrder model) := by
  interval_cases r
  · exact S00.in_known_models known ord
  · exact S01.in_known_models known ord
  · exact S02.in_known_models known ord

theorem actual_eight_seven_twoBeat_source_in_pruned_scans (M : MarkedOrder.{0})
    (size : Nat.card M.Point = 13) (profile : MarkedOrder.HasAtlasProfile M 8 1 7 1)
    (irreducible : NoSameColorBeat (fun z : M.Point => z = M.mark))
    (first : M.Point) (beat : UpBeat first ∨ DownBeat first)
    (second : {z : M.Point // z ≠ first}) (again : UpBeat second ∨ DownBeat second)
    (core : NoBeat {z : {z : M.Point // z ≠ first} // z ≠ second}) :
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
  obtain ⟨row,listed,repOrder,⟨iso⟩⟩ := regrowth_in_models lo hi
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

#print axioms regrowth_in_models
#print axioms actual_eight_seven_twoBeat_source_in_pruned_scans

end ThirteenElevenCore.Intermediate