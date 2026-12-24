module

public import FiniteTopologyR192Fin34MarkedArithmetic
public import FiniteTopologyR192Fin34IndexedBucketBridge
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open WeakDeletionMaskedBeat

private theorem arithmeticMask_eq (test : Nat → Bool) (n : Nat) :
    Fin34Arithmetic.mask test n = extensionMask test n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Fin34Arithmetic.mask, extensionMask, ih]

private theorem arithmeticLowerMasks_eq (n : Nat) (r : Rows) :
    Fin34Arithmetic.lowerMasks n r = lowerMasks n r := by
  unfold Fin34Arithmetic.lowerMasks lowerMasks
  congr 1
  funext i
  exact arithmeticMask_eq (fun j => strict r j i) n

private theorem arithmeticIndexedBeat_eq {n : Nat} (upper lower : Vector Nat n) (live : Nat) :
    Fin34Arithmetic.indexedBeat upper lower live = indexedMaskedBeat upper lower live := rfl

private theorem arithmeticGreedy_eq {n : Nat} (upper lower : Vector Nat n) (fuel live : Nat) :
    Fin34Arithmetic.greedy upper lower fuel live = maskedGreedy upper lower fuel live := by
  induction fuel generalizing live with
  | zero => rfl
  | succ fuel ih =>
    simp only [Fin34Arithmetic.greedy, maskedGreedy, Fin34Arithmetic.activePoints, activePoints,
      arithmeticIndexedBeat_eq, ih]
    rfl

private theorem arithmeticWeak_eq {n : Nat} (upper lower : Vector Nat n) (mark : Fin n) :
    Fin34Arithmetic.weak upper lower mark = maskedWeak upper lower mark := by
  simp only [Fin34Arithmetic.weak, maskedWeak, arithmeticGreedy_eq]

private theorem arithmeticBeat_eq {n : Nat} (upper lower : Vector Nat n) (live : Nat) (mark : Fin n) :
    Fin34Arithmetic.beat upper lower live mark = maskedBeat upper lower live mark := rfl

theorem arithmeticElementaryAccept_eq (seed : Rows) (mark : Fin 12) (d : DownUpDescriptor) :
    Fin34Arithmetic.elementaryAccept 12 seed mark d.below d.above =
      (let row := appendDownUp 12 seed d
       let upper := upperMasks 13 row
       let lower := lowerMasks 13 row
       !maskedWeak upper lower mark.castSucc || maskedBeat upper lower (fullMask 13) mark.castSucc) := by
  change (!Fin34Arithmetic.weak
      (upperMasks 13 (appendDownUp 12 seed d))
      (Fin34Arithmetic.lowerMasks 13 (appendDownUp 12 seed d)) mark.castSucc ||
    Fin34Arithmetic.beat
      (upperMasks 13 (appendDownUp 12 seed d))
      (Fin34Arithmetic.lowerMasks 13 (appendDownUp 12 seed d))
      (Fin34Arithmetic.mask (fun _ => true) 13) mark.castSucc) = _
  simp only [arithmeticLowerMasks_eq, arithmeticWeak_eq, arithmeticMask_eq, arithmeticBeat_eq, fullMask]

theorem markAcceptedIndexed_of_elementary (seed : Rows) (mark : Fin 12) (d : DownUpDescriptor)
    (accepted : Fin34Arithmetic.elementaryAccept 12 seed mark d.below d.above = true) :
    markAcceptedIndexed seed mark d = true := by
  rw [arithmeticElementaryAccept_eq] at accepted
  rcases Bool.or_eq_true_iff.mp accepted with nonweak | beat
  · simp [markAcceptedIndexed, nonweak]
  · simp [markAcceptedIndexed, beat]

#print axioms arithmeticElementaryAccept_eq
#print axioms markAcceptedIndexed_of_elementary

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
