module

public import FiniteTopologyModernSevenMaximalAttachments
public import FiniteTopologyEnumerate

@[expose] public section

set_option linter.style.haveILetI false
set_option maxHeartbeats 1500000

namespace FiniteTopology.MarkedOrder

open Topology ObstructionStructure DeepSevenMaximalAttachments

def singleMiddleBase (third : Bool) : Rows :=
  [8,8,if third then 8 else 0,0]

def singleMiddlePeaks : List Nat := [3,5,6,7,15]

private theorem singleMiddleBaseChecked : ∀ b : Bool, orderCheck 4 (singleMiddleBase b) = true := by
  decide +kernel

private theorem endOfSingleMiddleBase :
    ∀ (b : Bool) (j : Fin 4), strict (singleMiddleBase b) (3 : Fin 4) j = false := by
  decide +kernel

private theorem singleMiddleBaseCompare :
    ∀ (b : Bool) (i j : Fin 4), strict (singleMiddleBase b) i j = true ↔
      ((i = 0 ∨ i = 1 ∨ (i = 2 ∧ b = true)) ∧ j = 3) := by
  decide +kernel

private theorem fullMaskOnly :
    ∀ i : Fin 16, i.val ∈ singleMiddlePeaks → i.val.testBit 3 = true → i.val = 15 := by
  decide +kernel

private theorem legalSingleMiddleMasks :
    ∀ (third : Bool) (m : Fin 16), m.val ≠ 0 →
      lowerMaskCheck 4 (singleMiddleBase third) m.val = true →
      (∀ i : Fin 4, m.val ≠ extensionPrincipalLower 4 (singleMiddleBase third) i) →
      (m.val ∈ singleMiddlePeaks ∧ (third = true → m.val.testBit 3 = false)) := by
  decide +kernel

/-- The actual beat-free, one-middle eleven-point parent can be encoded with
three minima followed by its middle point. Its seven peaks have sorted
predecessor masks from the explicitly stated five possibilities. -/
theorem eleven_one_middle_parent_rows (P : Type u) [Fintype P] [PartialOrder P] [DecidableEq P]
    (size : Fintype.card P = 11) (connected : orderComponentCount P = 1)
    (clean : NoBeat P)
    (levels : ((minima P).card, (maxima P).card, (middle P).card) = (3,7,1)) :
    ∃ covers : Fin 7 → Nat, (List.ofFn covers) ∈ maskMultisets singleMiddlePeaks 7 0 ∧
      (∃ s t : Fin 7, s ≠ t ∧ covers s = 15 ∧ covers t = 15) ∧
      ∃ ord : StrictOrder 11 (maximalAttachmentRows 4 7 (singleMiddleBase false) covers),
        Nonempty (CategoryOrder ord ≃o P) := by
  classical
  have minCount : (minima P).card = 3 := congrArg (fun t : Nat × Nat × Nat => t.1) levels
  have maxCount : (maxima P).card = 7 := congrArg (fun t : Nat × Nat × Nat => t.2.1) levels
  have midCount : (middle P).card = 1 := congrArg (fun t : Nat × Nat × Nat => t.2.2) levels
  letI : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨point⟩ : Nonempty P := inferInstance
  have noIso := nontrivial_connected_no_isolated point
    ((orderComponentCount_eq_one_iff_connected point).mp connected)
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (middle P).card)
  have zm := mem_middle.mp hz
  obtain ⟨a,b,ab,aMin,bMin,az,bz⟩ := exists_two_minima_below clean zm.1
  let pairComplement := ((minima P).erase a).erase b
  have pairCount : pairComplement.card = 1 := by
    change (((minima P).erase a).erase b).card = 1
    have ain := mem_minima.mpr aMin
    have bin : b ∈ (minima P).erase a := Finset.mem_erase.mpr ⟨ab.symm,mem_minima.mpr bMin⟩
    rw [Finset.card_erase_of_mem bin, Finset.card_erase_of_mem ain, minCount]
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (by omega : 0 < pairComplement.card)
  obtain ⟨cb, left⟩ := Finset.mem_erase.mp hc
  obtain ⟨ca, cm⟩ := Finset.mem_erase.mp left
  have cMin := mem_minima.mp cm
  have za : z ≠ a := fun eq => zm.1 (eq.symm ▸ aMin)
  have zb : z ≠ b := fun eq => zm.1 (eq.symm ▸ bMin)
  have zc : z ≠ c := fun eq => zm.1 (eq.symm ▸ cMin)
  let nonmax := {p : P // ¬ IsMax p}
  letI : Fintype nonmax := Fintype.ofFinite _
  letI : Fintype {p : P // IsMax p} := Fintype.ofFinite _
  let complement : nonmax ⊕ {p : P // IsMax p} ≃ P :=
    (Equiv.sumComm _ _).trans (Equiv.sumCompl IsMax)
  let topAs : ({p : P // IsMax p}) ≃ (maxima P : Finset P) :=
    Equiv.subtypeEquivRight (fun _ => mem_maxima.symm)
  have topN : Fintype.card {p : P // IsMax p} = 7 :=
    (Fintype.card_congr topAs).trans ((Fintype.card_coe _).trans maxCount)
  have part := Fintype.card_congr complement
  rw [Fintype.card_sum, topN, size] at part
  have countBase : Fintype.card nonmax = 4 := by omega
  let label : Fin 4 → nonmax := ![
    ⟨a, fun high => noIso a ⟨aMin,high⟩⟩,
    ⟨b, fun high => noIso b ⟨bMin,high⟩⟩,
    ⟨c, fun high => noIso c ⟨cMin,high⟩⟩, ⟨z,zm.2⟩]
  have injection : Function.Injective label := by
    intro i j equal
    have same := congrArg Subtype.val equal
    fin_cases i <;> fin_cases j <;> simp [label,ab,ab.symm,ca,ca.symm,cb,cb.symm,
      za,za.symm,zb,zb.symm,zc,zc.symm] at same ⊢
  let eqv : Fin 4 ≃ nonmax := Equiv.ofBijective label
    ((Fintype.bijective_iff_injective_and_card label).mpr ⟨injection,by simp [countBase]⟩)
  let third := decide (c < z)
  let base : StrictOrder 4 (singleMiddleBase third) := orderCheck_sound (singleMiddleBaseChecked third)
  have noMinA (u : P) : ¬ u < a := aMin.not_lt
  have noMinB (u : P) : ¬ u < b := bMin.not_lt
  have noMinC (u : P) : ¬ u < c := cMin.not_lt
  have cmp (i j : Fin 4) : strict (singleMiddleBase third) i j = true ↔ (label i).val < (label j).val := by
    rw [singleMiddleBaseCompare]
    fin_cases i <;> fin_cases j <;>
      simp [label, third, noMinA, noMinB, noMinC, az,bz]
  let lab : CategoryOrder base ≃o nonmax := ⟨eqv, by
    intro i j
    let x : Fin 4 := i
    let y : Fin 4 := j
    change (label x).val ≤ (label y).val ↔ x = y ∨ strict (singleMiddleBase third) x y = true
    have equivEq : (label x).val = (label y).val ↔ x = y :=
      ⟨fun h => injection (Subtype.ext h), fun eq => congrArg (fun i => (label i).val) eq⟩
    rw [le_iff_eq_or_lt, equivEq, cmp x y]⟩
  obtain ⟨lower, admissible, source, iso⟩ :=
    covers_beatFreeMaximalAttachments P (show Fintype.card P = 4+7 from size) maxCount
      (by decide) connected clean base lab
  have masks (i : Fin 7) : lower i ∈ singleMiddlePeaks ∧
      (third = true → (lower i).testBit 3 = false) :=
    legalSingleMiddleMasks third ⟨lower i,admissible.bounded i⟩
      (admissible.nonempty i) (admissible.ideal i) (admissible.nonprincipal i)
  have notThird : third = false := by
    by_contra notFalse
    have yes : third = true := Bool.eq_true_of_not_eq_false notFalse
    obtain ⟨w,_,_,good,_⟩ := admissible.twoTopNeighbors 3 (endOfSingleMiddleBase third)
    exact Bool.false_ne_true ((masks w).2 yes |>.symm.trans good)
  have ret : List.ofFn lower ∈ maskMultisets singleMiddlePeaks 7 0 := by
    apply mem_maskMultisets_iff.mpr
    refine ⟨by simp,?_,?_⟩
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj ordered
      have hi' : i < 7 := by simpa using hi
      have hj' : j < 7 := by simpa using hj
      simpa only [List.getElem_ofFn] using
        admissible.sorted (show (⟨i,hi'⟩ : Fin 7) ≤ ⟨j,hj'⟩ from ordered.le)
    · intro r hr
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
      exact ⟨(masks i).1,Nat.zero_le _⟩
  have givesFull (i : Fin 7) (hit : (lower i).testBit 3 = true) : lower i = 15 := by
    exact fullMaskOnly ⟨lower i,admissible.bounded i⟩ (masks i).1 hit
  obtain ⟨s,t,distinct,hs,ht⟩ := admissible.twoTopNeighbors 3 (endOfSingleMiddleBase third)
  refine ⟨lower,ret,⟨s,t,distinct,givesFull s hs,givesFull t ht⟩,?_⟩
  have clearRows := congrArg (fun b => maximalAttachmentRows 4 7 (singleMiddleBase b) lower) notThird
  have haveOriginal : ∃ ord : StrictOrder 11 (maximalAttachmentRows 4 7 (singleMiddleBase third) lower),
      Nonempty (CategoryOrder ord ≃o P) := ⟨source,iso⟩
  exact clearRows ▸ haveOriginal

#print axioms eleven_one_middle_parent_rows

end FiniteTopology.MarkedOrder