module

public import FiniteTopologyLSSharedMinimalFoldCoverBound
public import FiniteTopologyR865OriginalBeatPathRetraction
public import FiniteTopologyLSWeakDeletionRigidTwoBeatCoreChain
public import FiniteTopologyThirteenDeepSixHeightRigidity
import all FiniteTopologyElevenDeepSixFourCoreBoundary
import Batteries.Tactic.OpenPrivate

@[expose] public section
set_option maxHeartbeats 2800000
set_option maxRecDepth 32000

open private FiniteTopology.MarkedOrder.T11DeepSixFour.ordinaryPath_of_beatDeletionPath
  from FiniteTopologyElevenDeepSixFourCoreBoundary

namespace FiniteTopology.WeakTwoThirteenSevenTwoModern

open Topology SharedMinimalFold MarkedOrder.T11DeepSixFour

private theorem exists_named_dominator {P : Type*} [PartialOrder P] {x : P}
    (beat : UpBeat x ∨ DownBeat x) : ∃ y, BeatDominatedBy x y := by
  rcases beat with ⟨y,edge,least⟩ | ⟨y,edge,greatest⟩
  · exact ⟨y,Or.inl ⟨edge,least⟩⟩
  · exact ⟨y,Or.inr ⟨edge,greatest⟩⟩

/-- The retained height-one core inequality uses the ordinary source and target covers only. -/
theorem no_low_cover_of_height_one_core_eleven
    {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] {a b : Nat}
    (size : Nat.card P = 13) {t : Finset P}
    (path : BeatDeletionPath (Finset.univ : Finset P) t)
    (clean : NoBeat t) (cardCore : Nat.card t = 11) (height : HeightLEOne t)
    (x : P) (point : IsWeakPoint x) (connected : orderComponentCount P = 1)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) b)
    (drop : b + 1 < a) (tooLow : 2 * b - 1 < a) : False := by
  classical
  let all : (Finset.univ : Finset P) ≃o P :=
    ⟨⟨Subtype.val,fun z => ⟨z,Finset.mem_univ z⟩,fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩
  have transport := ordinaryPath_of_beatDeletionPath path
  obtain ⟨_, ⟨hom⟩⟩ := path.retained_orderRetraction_and_lowerHomotopy
  have profile := before.of_homotopyEquiv
    ((lowerSetHomeomorph all.symm).toHomotopyEquiv.trans hom).symm
  have linked := transport.components.symm.trans ((orderComponentCount_congr all).trans connected)
  have contained : x ∈ t := marked_in_beat_core_of_ordinary_drop path x profile after (by omega)
  let mark : t := ⟨x,contained⟩
  let base := mark
  have reaches := (orderComponentCount_eq_one_iff_connected base).mp linked
  have position := path.core_mark_is_middle_or_ambient_minimal_of_drop mark drop before after
  have minimum : IsMin x := by
    rcases position.2 with mid | min
    · obtain ⟨u,below⟩ := not_isMin_iff.mp mid
      obtain ⟨v,above⟩ := not_isMax_iff.mp position.1
      exact (height below above).elim
    · exact min
  have gap : Fintype.card P = t.card + 2 := by
    rw [Nat.card_eq_fintype_card] at size
    rw [Nat.card_eq_fintype_card,Fintype.card_coe] at cardCore
    omega
  obtain ⟨y,z,zy,first,second,terminal⟩ := path.exists_two_beat_deletions_from_univ gap
  have still : x ∈ ((Finset.univ : Finset P).erase y).erase z := terminal ▸ contained
  obtain ⟨xz,remaining⟩ := Finset.mem_erase.mp still
  have xy := (Finset.mem_erase.mp remaining).1
  obtain ⟨d,near⟩ := exists_named_dominator first
  have rigid {u c : P} (apart : u ≠ x) (beat : BeatDominatedBy u c) : c = x :=
    rigid_of_two_steps_height_one path clean gap height point before after
      (by omega) xy.symm near ⟨z,zy⟩ second apart beat
  have attachY : BeatDominatedBy y x := (rigid xy.symm near) ▸ near
  obtain ⟨secondName,nearSecond⟩ := exists_named_dominator second
  let C := {u : P // u ≠ y ∧ u ≠ z}
  have membership (u : C) : u.val ∈ t := by
    rw [terminal]
    exact Finset.mem_erase.mpr ⟨u.property.2,Finset.mem_erase.mpr ⟨u.property.1,Finset.mem_univ _⟩⟩
  have avoids (u : t) : u.val ≠ y ∧ u.val ≠ z := by
    have survives : u.val ∈ ((Finset.univ : Finset P).erase y).erase z := by
      rw [← terminal]
      exact u.property
    obtain ⟨awayZ,first⟩ := Finset.mem_erase.mp survives
    exact ⟨(Finset.mem_erase.mp first).1,awayZ⟩
  let identify : C ≃o t :=
    ⟨⟨fun u => ⟨u.val,membership u⟩,fun u => ⟨u.val,avoids u⟩,
      fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩
  have localHeight : HeightLEOne C := fun _ _ _ ab bc => height (identify.strictMono ab) (identify.strictMono bc)
  have share := shared_second_dominator_of_height_one_retained_order zy xz.symm secondName.property
    attachY (fun {_ _} apart beat => rigid apart beat) nearSecond localHeight
  have attachZ : BeatDominatedBy z x := share.2
  have aboveY : x < y := attachY.elim (fun up => (minimum.not_lt up.1).elim) And.left
  have aboveZ : x < z := attachZ.elim (fun up => (minimum.not_lt up.1).elim) And.left
  let newBase := identify.symm base
  have localConnected (u : C) : (comparabilitySetoid C).r u newBase := by
    have rel : (comparabilitySetoid C).r (identify.symm (identify u)) newBase :=
      Relation.ReflTransGen.lift identify.symm
        (fun _ _ edge => edge.imp (fun ab => identify.symm.monotone ab)
          (fun ba => identify.symm.monotone ba)) _ _ (reaches (identify u))
    simpa only [newBase,OrderIso.symm_apply_apply] using rel
  have ordinary := profile.of_homeomorph (lowerSetHomeomorph identify)
  have bound := ordinary_le_two_mul_target_sub_one_of_shared_minimum minimum aboveY aboveZ
    zy.symm attachY attachZ point localHeight newBase localConnected ordinary after
  omega

/-- No actual two-chart survivor can come from an ordinary-seven height-one terminal core. -/
theorem original_seven_height_one_core_floor
    {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] {b : Nat}
    (size : Nat.card P = 13) {t : Finset P}
    (path : BeatDeletionPath (Finset.univ : Finset P) t)
    (clean : NoBeat t) (cardCore : Nat.card t = 11) (height : HeightLEOne t)
    (x : P) (point : IsWeakPoint x) (connected : orderComponentCount P = 1)
    (before : HasOrdinaryCategory (WithLowerSet P) 7)
    (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) b) : 4 ≤ b := by
  by_contra! low
  exact no_low_cover_of_height_one_core_eleven
    size path clean cardCore height x point connected before after (by omega) (by omega)

#print axioms no_low_cover_of_height_one_core_eleven
#print axioms original_seven_height_one_core_floor

end FiniteTopology.WeakTwoThirteenSevenTwoModern
