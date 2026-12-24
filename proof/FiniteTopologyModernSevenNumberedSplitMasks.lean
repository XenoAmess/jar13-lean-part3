module

public import FiniteTopologyBridge
public import FiniteTopologyModernWeakParentHeightOne

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

open Topology

theorem bitCount10_eq_maskFace (m : Nat) :
    (List.range 10).countP m.testBit = (maskFace 10 m).card := by
  rw [List.countP_eq_length_filter]
  exact sizeMask_eq_card _ _

/-- Numerical masks of the two centers of a normalized split. -/
structure NumberedSplitMasks {P : Type*} [PartialOrder P] (x y z : P)
    (labels : Fin 10 ≃ {p : P // p ≠ y ∧ p ≠ z}) (neighbours : Nat) where
  first : Nat
  second : Nat
  firstBound : first < 2 ^ 10
  secondBound : second < 2 ^ 10
  firstBelow : ∀ i, first.testBit (i : Fin 10) = true ↔ (labels i).val < y
  secondBelow : ∀ i, second.testBit (i : Fin 10) = true ↔ (labels i).val < z
  unionMask : first ||| second = neighbours
  shared : (List.range 10).countP (first &&& second).testBit = 1
  firstLarge : 2 ≤ (List.range 10).countP first.testBit
  secondLarge : 2 ≤ (List.range 10).countP second.testBit

/-- In a numbered two-star lower link, the center masks cover the old
neighborhood, share one label, and both contain at least two labels if
neither center is a down beat. -/
noncomputable def numbered_split_masks {P : Type*} [PartialOrder P]
    {x y z : P} (labels : Fin 10 ≃ {p : P // p ≠ y ∧ p ≠ z}) (neighbours : Nat)
    (bound : neighbours < 2 ^ 10)
    (bits : ∀ i : Fin 10, neighbours.testBit i = true ↔ (labels i).val < x)
    (hy : y < x) (hz : z < x) (offY : ¬ y ≤ z) (offZ : ¬ z ≤ y)
    (covers : ∀ p : P, p < x → p ≤ y ∨ p ≤ z)
    (overlap : ∃! p : P, p < y ∧ p < z)
    (noDownY : ¬ DownBeat y) (noDownZ : ¬ DownBeat z) :
    NumberedSplitMasks x y z labels neighbours := by
  classical
  let A := (Finset.univ : Finset (Fin 10)).filter fun i => (labels i).val < y
  let B := (Finset.univ : Finset (Fin 10)).filter fun i => (labels i).val < z
  let a := faceCode A
  let b := faceCode B
  obtain ⟨aBound,aSet⟩ := faceCode_spec A
  obtain ⟨bBound,bSet⟩ := faceCode_spec B
  have codeA (i : Fin 10) : a.testBit i = true ↔ (labels i).val < y := by
    rw [← mem_maskFace]
    change i ∈ maskFace 10 (faceCode A) ↔ (labels i).val < y
    rw [aSet]
    simp [A]
  have codeB (i : Fin 10) : b.testBit i = true ↔ (labels i).val < z := by
    rw [← mem_maskFace]
    change i ∈ maskFace 10 (faceCode B) ↔ (labels i).val < z
    rw [bSet]
    simp [B]
  have unionMask : a ||| b = neighbours := by
    apply maskFace_injective (Nat.or_lt_two_pow aBound bBound) bound
    ext i
    rw [mem_maskFace, mem_maskFace, Nat.testBit_or, Bool.or_eq_true, codeA, codeB, bits]
    constructor
    · exact fun h => h.elim (fun ay => ay.trans hy) (fun bz => bz.trans hz)
    · intro low
      rcases covers _ low with ay | bz
      · exact Or.inl (lt_of_le_of_ne ay (labels i).property.1)
      · exact Or.inr (lt_of_le_of_ne bz (labels i).property.2)
  let p := overlap.exists.choose
  have both : p < y ∧ p < z := overlap.exists.choose_spec
  have one (v : P) (hv : v < y ∧ v < z) : v = p := by
    obtain ⟨q, _, unique⟩ := overlap
    exact (unique v hv).trans (unique p both).symm
  let point : {p : P // p ≠ y ∧ p ≠ z} := ⟨p,both.1.ne,both.2.ne⟩
  let index := labels.symm point
  have indexAt : (labels index).val = p := congrArg Subtype.val (labels.apply_symm_apply point)
  have sharedSet : maskFace 10 (a &&& b) = {index} := by
    ext i
    rw [mem_maskFace, Nat.testBit_and, Bool.and_eq_true, codeA, codeB, Finset.mem_singleton]
    exact ⟨fun hit => labels.injective (Subtype.ext ((one _ hit).trans indexAt.symm)),
      fun eq => eq.symm ▸ (indexAt.symm ▸ both)⟩
  have A2 : 2 ≤ A.card := by
    by_contra! tooFew
    have atIndex : index ∈ A := by simp [A,indexAt,both.1]
    apply noDownY
    refine ⟨p,both.1,fun w wy => ?_⟩
    let w' : {p : P // p ≠ y ∧ p ≠ z} := ⟨w,wy.ne,fun eq => offZ (eq ▸ wy.le)⟩
    let j := labels.symm w'
    have jAt : (labels j).val = w := congrArg Subtype.val (labels.apply_symm_apply w')
    have atJ : j ∈ A := by simp [A,jAt,wy]
    have same := Finset.card_le_one.mp (by omega : A.card ≤ 1) j atJ index atIndex
    exact ((jAt.symm.trans (congrArg (fun i => (labels i).val) same)).trans indexAt).le
  have B2 : 2 ≤ B.card := by
    by_contra! tooFew
    have atIndex : index ∈ B := by simp [B,indexAt,both.2]
    apply noDownZ
    refine ⟨p,both.2,fun w wz => ?_⟩
    let w' : {p : P // p ≠ y ∧ p ≠ z} := ⟨w,fun eq => offY (eq ▸ wz.le),wz.ne⟩
    let j := labels.symm w'
    have jAt : (labels j).val = w := congrArg Subtype.val (labels.apply_symm_apply w')
    have atJ : j ∈ B := by simp [B,jAt,wz]
    have same := Finset.card_le_one.mp (by omega : B.card ≤ 1) j atJ index atIndex
    exact ((jAt.symm.trans (congrArg (fun i => (labels i).val) same)).trans indexAt).le
  refine ⟨a,b,aBound,bBound,codeA,codeB,unionMask,?_,?_,?_⟩
  · rw [bitCount10_eq_maskFace, sharedSet, Finset.card_singleton]
  · rw [bitCount10_eq_maskFace, show maskFace 10 a = A from aSet]
    exact A2
  · rw [bitCount10_eq_maskFace, show maskFace 10 b = B from bSet]
    exact B2

#print axioms numbered_split_masks

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame