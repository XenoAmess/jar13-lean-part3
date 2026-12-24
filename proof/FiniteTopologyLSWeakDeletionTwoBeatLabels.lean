module

public import FiniteTopologyPaddedWeakRestoration
public import FiniteTopologyOnePointBeatClone
import all FiniteTopologyPaddedWeakRestoration
import FiniteTopologyElevenDeepSixFourCoreBoundary
import all FiniteTopologyCategoryDepthSupport
import Batteries.Tactic.OpenPrivate

@[expose] public section
set_option maxHeartbeats 1800000

/-! Extract the two actual ambient labels of a beat path of length two. -/

namespace FiniteTopology

open private eraseWholeOrderIso from FiniteTopologyPaddedWeakRestoration

theorem BeatDeletionPath.exists_two_beat_deletions_from_univ
    {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] {t : Finset P}
    (path : BeatDeletionPath Finset.univ t) (gap : Fintype.card P = t.card + 2) :
    ∃ y z : P, ∃ away : z ≠ y,
      (UpBeat y ∨ DownBeat y) ∧
      (UpBeat (⟨z,away⟩ : {p : P // p ≠ y}) ∨ DownBeat (⟨z,away⟩ : {p : P // p ≠ y})) ∧
      t = ((Finset.univ : Finset P).erase y).erase z := by
  classical
  cases path with
  | done => simp at gap
  | @step s t p pBeat tail =>
    let whole : (Finset.univ : Finset P) ≃o P :=
      ⟨⟨Subtype.val,fun v => ⟨v,Finset.mem_univ v⟩,fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩
    have first := ((upBeat_iff_orderIso_apply whole p).or (downBeat_iff_orderIso_apply whole p)).mp pBeat
    have removeP : ((Finset.univ : Finset P).erase p.val).card + 1 = Fintype.card P := by
      simpa only [Finset.card_univ] using Finset.card_erase_add_one p.property
    cases tail with
    | done => omega
    | @step s' t q qBeat rest =>
      have removeQ : (((Finset.univ : Finset P).erase p.val).erase q.val).card + 1 =
          ((Finset.univ : Finset P).erase p.val).card :=
        Finset.card_erase_add_one q.property
      have exactCore : t = (((Finset.univ : Finset P).erase p.val).erase q.val) :=
        Finset.eq_of_subset_of_card_le rest.subset (by omega)
      let quotient := eraseWholeOrderIso p.val
      have second := ((upBeat_iff_orderIso_apply quotient q).or (downBeat_iff_orderIso_apply quotient q)).mp qBeat
      exact ⟨p.val,q.val,(Finset.mem_erase.mp q.property).1,first,second,exactCore⟩

#print axioms BeatDeletionPath.exists_two_beat_deletions_from_univ

end FiniteTopology
