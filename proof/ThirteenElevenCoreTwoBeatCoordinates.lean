module

public import ThirteenElevenCoreShallowSeeds
public import ThirteenOneBeatAnchoredScanner

@[expose] public section

namespace ThirteenElevenCore

open FiniteTopology Topology
open ThirteenNoBeatLayout.OneBeatCore
  (deletedCard_add_one beatDeletion_ordinary_connected marked_profile_eight_seven_mark_nonbeat
    pinned_beatWitness_iff mem_descriptorsAt_of_anchored descriptorsAt)

private theorem first_removed_point_has_mark_anchor {M : MarkedOrder.{0}}
    (profile : MarkedOrder.HasAtlasProfile M 8 1 7 1)
    (irreducible : NoSameColorBeat (fun x : M.Point => x = M.mark))
    {first : M.Point} (beat : UpBeat first ∨ DownBeat first) :
    BeatDominatedBy first M.mark := by
  classical
  have away : first ≠ M.mark := fun h =>
    marked_profile_eight_seven_mark_nonbeat M profile (h ▸ beat)
  rcases beat with ⟨d,edge,least⟩ | ⟨d,edge,greatest⟩
  · by_cases h : d = M.mark
    · subst d
      exact Or.inl ⟨edge,least⟩
    · exact ((noSameColorBeat_mark_iff M.mark).mp irreducible first d away h
        (Or.inl ⟨edge,least⟩)).elim
  · by_cases h : d = M.mark
    · subst d
      exact Or.inr ⟨edge,greatest⟩
    · exact ((noSameColorBeat_mark_iff M.mark).mp irreducible first d away h
        (Or.inr ⟨edge,greatest⟩)).elim

theorem actual_eight_seven_twoBeat_source_has_finite_coordinates (M : MarkedOrder.{0})
    (size : Nat.card M.Point = 13) (profile : MarkedOrder.HasAtlasProfile M 8 1 7 1)
    (irreducible : NoSameColorBeat (fun z : M.Point => z = M.mark))
    (first : M.Point) (beat : UpBeat first ∨ DownBeat first)
    (second : {z : M.Point // z ≠ first}) (again : UpBeat second ∨ DownBeat second)
    (core : NoBeat {z : {z : M.Point // z ≠ first} // z ≠ second}) :
    ∃ r, 2 ≤ r ∧ r ≤ 4 ∧
      ∃ one ∈ beatInsertionDescriptors 11 (seedRows r),
        ∃ mark : Fin 12, ∃ two ∈ descriptorsAt (appendDownUp 11 (seedRows r) one) mark,
          ∃ ord : StrictOrder 13 (appendDownUp 12 (appendDownUp 11 (seedRows r) one) two),
            ∃ labels : CategoryOrder ord ≃o M.Point,
              labels mark.castSucc = M.mark ∧ labels (Fin.last 12) = first := by
  classical
  have name := first_removed_point_has_mark_anchor profile irreducible beat
  have nonbeat := marked_profile_eight_seven_mark_nonbeat M profile
  have survives : M.mark ≠ first := fun h => nonbeat (h.symm ▸ beat)
  obtain ⟨_, finite, connected, ends⟩ := profile
  letI : Finite M.Point := finite
  letI : Fintype M.Point := Fintype.ofFinite M.Point
  let Q := {z : M.Point // z ≠ first}
  let R := {z : Q // z ≠ second}
  have data := MarkedOrder.WeakDeletionProfiles.holds ends
  have around := (orderComponentCount_eq_one_iff_connected M.mark).mp connected
  obtain ⟨_,base1,paths1⟩ := beatDeletion_ordinary_connected M.mark around beat data.2.1.1
  have qProfile := (orderCategoryDepthAt_iff_of_beatDeletion beat).mp data.2.1
  obtain ⟨_,base2,paths2⟩ := beatDeletion_ordinary_connected base1 paths1 again qProfile.1
  have rProfile := (orderCategoryDepthAt_iff_of_beatDeletion again).mp qProfile
  have sizeQ : Nat.card Q + 1 = Nat.card M.Point := deletedCard_add_one first
  have sizeR : Nat.card R + 1 = Nat.card Q := deletedCard_add_one second
  have coreSize : Nat.card R = 11 := by omega
  obtain ⟨r,lo,hi,seed,⟨baseIso⟩⟩ :=
    ordinary_eight_depth_one_eleven_noBeat_seed base2 paths2 core coreSize rProfile
  let middle := encodePinnedDownUp seed second baseIso
  let expanded := encodePinnedDownUp middle.order first middle.iso
  let oldMark : Fin 12 := middle.iso.symm ⟨M.mark,survives⟩
  have coreMark : (middle.iso (show CategoryOrder middle.order from oldMark)).val = M.mark :=
    congrArg Subtype.val (middle.iso.apply_symm_apply _)
  have witness : BeatDominatedBy first (middle.iso (show CategoryOrder middle.order from oldMark)).val :=
    coreMark.symm ▸ name
  have named := (pinned_beatWitness_iff expanded oldMark).mp witness
  exact ⟨r,lo,hi,middle.descriptor,middle.mem_beatInsertionDescriptors again,
    oldMark,expanded.descriptor,mem_descriptorsAt_of_anchored expanded.admissible named,
    expanded.order,expanded.iso,(expanded.old oldMark).trans coreMark,expanded.last⟩

#print axioms actual_eight_seven_twoBeat_source_has_finite_coordinates

end ThirteenElevenCore
