module

public import FiniteTopologyModernThirteenDeepSevenSameCandidateGate
public import FiniteTopologyDeepEightOldDominatorGate
public import FiniteTopologyDeepEightStrictDropMask
import all FiniteTopologyDeepEightStrictDropMask
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.DeepEightScreen

open MarkedOrder WeakDeletionMaskedBeat
open private upperSideDominates_sound lowerSideDominates_sound vectorGetOfFn
  from FiniteTopologyDeepEightStrictDropMask

private theorem append_dominator_bits {n a b : Nat} {x : Fin n} {pa pb : Bool}
    (related : a.testBit x = true) (sub : faceSubset a (b ||| 2 ^ x.val) = true)
    (implies : pa = true → pb = true) :
    (appendMaskBit a pa n).testBit x = true ∧
      faceSubset (appendMaskBit a pa n) (appendMaskBit b pb n ||| 2 ^ x.val) = true := by
  constructor
  · simp only [appendMaskBit, Nat.testBit_or, related, Bool.true_or]
  · apply faceSubset_iff.mpr
    intro i hi
    simp only [appendMaskBit, Nat.testBit_or, Bool.or_eq_true] at hi ⊢
    rcases hi with regular | fresh
    · have contained := faceSubset_iff.mp sub i regular
      simp only [Nat.testBit_or, Bool.or_eq_true] at contained
      exact contained.elim (fun ordinary => Or.inl (Or.inl ordinary)) Or.inr
    · have on : pa = true := by
        cases pa
        · simp at fresh
        · rfl
      rw [on] at fresh
      exact Or.inl (Or.inr (by simpa only [implies on, ite_true] using fresh))

theorem OldDominator.check_appended (claim : OldDominator) {r : Rows} {mark : Fin 12} {d : DownUpDescriptor}
    (old : claim.holds r mark = true) (spared : claim.survives d = true) :
    (KnownDominator.mk claim.lower claim.point.castSucc claim.witness.castSucc).check
      (appendDownUp 12 r d) mark.castSucc = true := by
  let cert : KnownDominator := ⟨claim.lower, claim.point.castSucc, claim.witness.castSucc⟩
  change cert.check (appendDownUp 12 r d) mark.castSucc = true

  have badMark : (claim.witness.castSucc != mark.castSucc) = true := by
    have different := bne_iff_ne.mp ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp old).1).1)
    exact bne_iff_ne.mpr (fun eq => different (Fin.ext (congrArg (fun i : Fin 13 => i.val) eq)))
  by_cases lower : claim.lower = true
  · simp only [OldDominator.holds, OldDominator.survives, lower, ite_true, Bool.and_eq_true_iff] at old spared
    have implication : d.above.testBit claim.point = true → d.above.testBit claim.witness = true := by
      intro bit
      simpa [bit] using spared
    have intact := append_dominator_bits (x := claim.witness) old.1.2 old.2 implication
    have first : extensionBelow 13 (appendDownUp 12 r d) claim.point.val =
        appendMaskBit (extensionBelow 12 r claim.point) (d.above.testBit claim.point) 12 := by
      simpa only [appendedLowerMask, Fin.lastCases_castSucc, Fin.val_castSucc] using
        (appendedLowerMask_eq r d claim.point.castSucc).symm
    have second : extensionBelow 13 (appendDownUp 12 r d) claim.witness.val =
        appendMaskBit (extensionBelow 12 r claim.witness) (d.above.testBit claim.witness) 12 := by
      simpa only [appendedLowerMask, Fin.lastCases_castSucc, Fin.val_castSucc] using
        (appendedLowerMask_eq r d claim.witness.castSucc).symm
    unfold KnownDominator.check
    simp only [cert, lower, ite_true, Fin.val_castSucc, first, second]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨badMark, intact.1⟩, intact.2⟩
  · have up : claim.lower = false := Bool.eq_false_iff.mpr lower
    simp only [OldDominator.holds, OldDominator.survives, up, Bool.false_eq_true, ite_false,
      Bool.and_eq_true_iff] at old spared
    have implication : d.below.testBit claim.point = true → d.below.testBit claim.witness = true := by
      intro bit
      simpa [bit] using spared
    have intact := append_dominator_bits (x := claim.witness) old.1.2 old.2 implication
    have first : extensionAbove 13 (appendDownUp 12 r d) claim.point.val =
        appendMaskBit (extensionAbove 12 r claim.point) (d.below.testBit claim.point) 12 := by
      simpa only [appendedUpperMask, Fin.lastCases_castSucc, Fin.val_castSucc] using
        (appendedUpperMask_eq r d claim.point.castSucc).symm
    have second : extensionAbove 13 (appendDownUp 12 r d) claim.witness.val =
        appendMaskBit (extensionAbove 12 r claim.witness) (d.below.testBit claim.witness) 12 := by
      simpa only [appendedUpperMask, Fin.lastCases_castSucc, Fin.val_castSucc] using
        (appendedUpperMask_eq r d claim.witness.castSucc).symm
    unfold KnownDominator.check
    simp only [cert, up, Bool.false_eq_true, ite_false, Fin.val_castSucc, first, second]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨badMark, intact.1⟩, intact.2⟩

theorem KnownDominator.rejects_same_seven {r : Rows} (ord : StrictOrder 13 r) (mark : Fin 13)
    (data : KnownDominator) (checked : data.check r mark = true)
    (actual : HasAtlasProfile (ofRows ord mark) 7 2 7 1) :
    ¬ NoSameColorBeat (fun p : CategoryOrder ord => p = mark) := by
  intro irreducible
  have beat : BeatDominatedBy (show CategoryOrder ord from data.point)
      (show CategoryOrder ord from data.witness) := by
    by_cases lower : data.below = true
    · simp only [KnownDominator.check, lower, ite_true, Bool.and_eq_true_iff] at checked
      apply lowerSideDominates_sound ord
      rw [sideDominates, lowerMasks, vectorGetOfFn, vectorGetOfFn]
      exact Bool.and_eq_true_iff.mpr ⟨checked.1.2, checked.2⟩
    · have notLower : data.below = false := Bool.eq_false_iff.mpr lower
      simp only [KnownDominator.check, notLower, Bool.false_eq_true, ite_false, Bool.and_eq_true_iff] at checked
      apply upperSideDominates_sound ord
      rw [sideDominates, upperMasks, vectorGetOfFn, vectorGetOfFn]
      exact Bool.and_eq_true_iff.mpr ⟨checked.1.2, checked.2⟩
  have equal : data.witness = mark :=
    MarkedOrder.ThirteenDeepSevenSame.irreducible_beat_dominator_eq_mark
      (ofRows ord mark) actual irreducible beat
  have neq := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  simp [equal] at neq

#print axioms OldDominator.check_appended
#print axioms KnownDominator.rejects_same_seven

end FiniteTopology.DeepEightScreen
