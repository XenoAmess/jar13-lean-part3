module

public import FiniteTopologyLSWeakDeletionMaskedBeat
public import FiniteTopologyLSMarkedCatalogueSeedCheck
import all FiniteTopologyLSMarkedCatalogueSeedCheck

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour

open Topology WeakDeletionMaskedBeat

/-- The original marked-source gate, with a shared upper and lower mask table. -/
def markRejected {n : Nat} (row : Rows) (mark : Fin n) : Bool :=
  let upper := upperMasks n row
  let lower := lowerMasks n row
  maskedBeat upper lower (fullMask n) mark || !maskedWeak upper lower mark ||
    !irreducibleAt row mark

theorem markRejected_false {n : Nat} {r : Rows} (order : StrictOrder n r)
    (mark : CategoryOrder order) (weak : IsWeakPoint mark)
    (nonBeat : ¬ (UpBeat mark ∨ DownBeat mark))
    (irreducible : NoSameColorBeat (fun y => y = mark)) :
    markRejected r (show Fin n from mark) = false := by
  have weakCheck : maskedWeak (upperMasks n r) (lowerMasks n r) mark = true :=
    (maskedWeak_iff order mark).mpr
      ((greedyWeakCheck_iff order List.nodup_range (fun _ => List.mem_range.mp) mark.val).mpr
        ((weakWithin_iff_isWeakPoint order mark).mpr weak))
  have beatCheck : maskedBeat (upperMasks n r) (lowerMasks n r) (fullMask n) (show Fin n from mark) = false := by
    rw [maskedBeat_eq, activePoints_fullMask]
    exact Bool.eq_false_iff.mpr (fun found => nonBeat ((beatWithin_full_iff order mark).mp found))
  have rigidCheck : irreducibleAt r (show Fin n from mark) = true := by
    simp only [irreducibleAt, decide_eq_true_eq]
    intro y d away other
    exact (noSameColorBeat_mark_iff mark).mp irreducible y d away other
  simp only [markRejected, weakCheck, beatCheck, rigidCheck, Bool.not_true, Bool.false_or]

/-- Relabeling preserves rigidity at the specified mark. -/
theorem sameColorBeat_absent_of_markedIso {P Q : Type} [PartialOrder P] [PartialOrder Q]
    {x : P} {p : Q} (e : Q ≃o P) (marked : e p = x)
    (irreducible : NoSameColorBeat (fun y : P => y = x)) :
    NoSameColorBeat (fun y : Q => y = p) := by
  apply (noSameColorBeat_mark_iff p).mpr
  intro y d hy hd beat
  have away (q : Q) (different : q ≠ p) : e q ≠ x := by
    rw [← marked]
    exact fun same => different (e.injective same)
  apply (noSameColorBeat_mark_iff x).mp irreducible (e y) (e d) (away y hy) (away d hd)
  rcases beat with ⟨step, bound⟩ | ⟨step, bound⟩
  · left
    refine ⟨e.strictMono step, fun z hz => ?_⟩
    obtain ⟨q, rfl⟩ := e.surjective z
    exact e.monotone (bound q (e.lt_iff_lt.mp hz))
  · right
    refine ⟨e.strictMono step, fun z hz => ?_⟩
    obtain ⟨q, rfl⟩ := e.surjective z
    exact e.monotone (bound q (e.lt_iff_lt.mp hz))

#print axioms markRejected_false
#print axioms sameColorBeat_absent_of_markedIso

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour
