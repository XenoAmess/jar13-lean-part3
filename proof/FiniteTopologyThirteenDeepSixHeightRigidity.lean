module

public import FiniteTopologyNoBeatRetractPersistence
public import FiniteTopologyElevenDeepSixFourHeightOne
public import FiniteTopologyLSWeakDeletionExtremeCoreReplacement
public import FiniteTopologyLSWeakDeletionTwoBeatLabels
import all FiniteTopologyLSWeakDeletionExtremeCoreReplacement
import all FiniteTopologyElevenDeepSixFourCoreBoundary
import Batteries.Tactic.OpenPrivate

@[expose] public section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

namespace FiniteTopology
open Topology MarkedOrder.T11DeepSixFour
open private FiniteTopology.BeatDeletionPath.exists_orderRetraction_of_univ
  from FiniteTopologyLSWeakDeletionExtremeCoreReplacement
open private FiniteTopology.MarkedOrder.T11DeepSixFour.noBeat_of_iso
  from FiniteTopologyElevenDeepSixFourCoreBoundary

/-- A minimal height-one retract of codimension two forces the attachment of
any beat that can start a two-step deletion. The target need only be smaller
in ordinary category. -/
theorem forced_dominator_of_two_steps_height_one
    {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] {t : Finset P}
    (path : BeatDeletionPath Finset.univ t) (clean : NoBeat t)
    (gap : Fintype.card P = t.card + 2) (height : HeightLEOne t)
    {x : P} (point : IsWeakPoint x) {a b : Nat}
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasCategoricalOpenCover (WithLowerSet {p : P // p ≠ x}) b)
    (drop : b < a) {u d : P} (apart : u ≠ x) (beat : BeatDominatedBy u d)
    (v : {z : P // z ≠ u}) (second : UpBeat v ∨ DownBeat v) : d = x := by
  classical
  by_contra other
  obtain ⟨point',⟨left⟩,⟨right⟩⟩ := beat.commute_weakDeletion other apart.symm point
  obtain ⟨r,fix⟩ := path.exists_orderRetraction_of_univ
  let i : t →o P := ⟨Subtype.val,fun _ _ e => e⟩
  obtain ⟨j,s,first⟩ := noBeat_retract_after_beat clean i r fix beat.isBeat
  obtain ⟨k,w,last⟩ := noBeat_retract_after_beat clean j s first second
  let Q := {z : P // z ≠ u}
  let A := {q : Q // q ≠ v}
  have card : Nat.card t = Nat.card A := by
    simp only [A,Q,Nat.card_eq_fintype_card,ne_eq,Fintype.card_subtype_compl,
      Fintype.card_subtype_eq,Fintype.card_coe,gap]
    omega
  obtain ⟨e⟩ := orderIso_of_equisized_retract k w last card
  have height' : HeightLEOne A :=
    fun _ _ _ ab bc => height (e.symm.strictMono ab) (e.symm.strictMono bc)
  have core : NoBeat A := noBeat_of_iso e clean
  have noWeak (q : A) : ¬ IsWeakPoint q :=
    fun h => (weakPoint_isBeat_of_heightLEOne height' h).elim (core q).1 (core q).2
  have marked := weakPoint_isBeat_of_delete_beat_heightLEOne_noWeakPoints second height' noWeak point'
  obtain ⟨middle⟩ := beatDeletion_lowerSubdivision_homotopyEquiv marked 0
  exact before.2 b drop (after.of_homotopyEquiv ((left.trans middle).trans right.symm))

/-- Once the first beat attaches to the mark it persists after every other
unmarked beat deletion. Hence the preceding result applies to every beat. -/
theorem rigid_of_two_steps_height_one
    {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] {t : Finset P}
    (path : BeatDeletionPath Finset.univ t) (clean : NoBeat t)
    (gap : Fintype.card P = t.card + 2) (height : HeightLEOne t)
    {x : P} (point : IsWeakPoint x) {a b : Nat}
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasCategoricalOpenCover (WithLowerSet {p : P // p ≠ x}) b)
    (drop : b < a) {y d : P} (yx : y ≠ x) (first : BeatDominatedBy y d)
    (z : {p : P // p ≠ y}) (second : UpBeat z ∨ DownBeat z)
    {u v : P} (apart : u ≠ x) (beat : BeatDominatedBy u v) : v = x := by
  have named := forced_dominator_of_two_steps_height_one path clean gap height point
    before after drop yx first z second
  by_cases uy : u = y
  · subst u
    exact forced_dominator_of_two_steps_height_one path clean gap height point
      before after drop yx beat z second
  have attached : BeatDominatedBy y x := named ▸ first
  exact forced_dominator_of_two_steps_height_one path clean gap height point before after
    drop apart beat ⟨y,(Ne.symm uy)⟩ (attached.restrict (S := fun p => p ≠ u) (Ne.symm uy) apart.symm).isBeat

#print axioms forced_dominator_of_two_steps_height_one
#print axioms rigid_of_two_steps_height_one
end FiniteTopology
