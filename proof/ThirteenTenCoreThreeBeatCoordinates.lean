module

public import ThirteenTenCoreFirstRegrowth
public import ThirteenOneBeatAnchoredScanner

@[expose] public section

namespace ThirteenTenCore

open FiniteTopology Topology
open ThirteenNoBeatLayout.OneBeatCore
  (deletedCard_add_one beatDeletion_ordinary_connected marked_profile_eight_seven_mark_nonbeat
    pinned_beatWitness_iff mem_descriptorsAt_of_anchored descriptorsAt)

theorem actual_eight_seven_threeBeat_source_has_finite_coordinates (M : MarkedOrder.{0})
    (size : Nat.card M.Point = 13) (profile : MarkedOrder.HasAtlasProfile M 8 1 7 1)
    (irreducible : NoSameColorBeat (fun z : M.Point => z = M.mark))
    (first : M.Point) (beat : UpBeat first ∨ DownBeat first)
    (second : {z : M.Point // z ≠ first}) (again : UpBeat second ∨ DownBeat second)
    (third : {z : {z : M.Point // z ≠ first} // z ≠ second}) (lastBeat : UpBeat third ∨ DownBeat third)
    (core : NoBeat {z : {z : {z : M.Point // z ≠ first} // z ≠ second} // z ≠ third}) :
    ∃ row ∈ representatives,
      ∃ grow ∈ beatInsertionDescriptors 11 row,
        ∃ mark : Fin 12, ∃ last ∈ descriptorsAt (appendDownUp 11 row grow) mark,
          ∃ ord : StrictOrder 13 (appendDownUp 12 (appendDownUp 11 row grow) last),
            ∃ labels : CategoryOrder ord ≃o M.Point, labels mark.castSucc = M.mark ∧
              labels (Fin.last 12) = first := by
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
  obtain ⟨row,listed,repOrder,⟨iso⟩⟩ := FirstRegrowth.representative_of_first_regrowth
    (lowest.mem_beatInsertionDescriptors lastBeat) lowest.order
  let rowIso : CategoryOrder repOrder ≃o R := by
    exact @OrderIso.trans (CategoryOrder repOrder) (CategoryOrder lowest.order) R
      inferInstance inferInstance inferInstance (@OrderIso.symm (CategoryOrder lowest.order) (CategoryOrder repOrder) inferInstance inferInstance iso) lowest.iso
  let middle := encodePinnedDownUp repOrder second rowIso
  let added := encodePinnedDownUp middle.order first middle.iso
  let mark : Fin 12 := middle.iso.symm ⟨M.mark,survives⟩
  have located : (middle.iso (show CategoryOrder middle.order from mark)).val = M.mark :=
    congrArg Subtype.val (middle.iso.apply_symm_apply _)
  have named : BeatDominatedBy first (middle.iso (show CategoryOrder middle.order from mark)).val :=
    located.symm ▸ anchored
  have valid := mem_descriptorsAt_of_anchored added.admissible ((pinned_beatWitness_iff added mark).mp named)
  exact ⟨row,listed,middle.descriptor,middle.mem_beatInsertionDescriptors again,
    mark,added.descriptor,valid,added.order,added.iso,(added.old mark).trans located,added.last⟩

#print axioms actual_eight_seven_threeBeat_source_has_finite_coordinates

end ThirteenTenCore
