module

public import FiniteTopologyLSMarkedThirteenElevenUpperCrownRetract
public import FiniteTopologyLSMarkedThirteenElevenUpperMaximaBound
import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology

structure TwoTopTree (P : Type*) [PartialOrder P] where
  left : P
  right : P
  joint : P
  notLeftRight : ¬ left ≤ right
  notRightLeft : ¬ right ≤ left
  aboveEvery : ∀ x : P, x ≤ left ∨ x ≤ right
  nonminimal : ∀ x : P, ¬ IsMin x → x = left ∨ x = right
  belowLeft : joint < left
  belowRight : joint < right
  onlyJoint : ∀ x : P, x ≤ left → x ≤ right → x = joint

namespace TwoTopTree

variable {P : Type*} [PartialOrder P]

def Left (t : TwoTopTree P) := {x : P // x < t.left ∧ ¬ x ≤ t.right}
def Right (t : TwoTopTree P) := {x : P // x < t.right ∧ ¬ x ≤ t.left}

def label (t : TwoTopTree P) : ((t.Left ⊕ t.Right) ⊕ Fin 3) → P
  | .inl (.inl x) => x.val
  | .inl (.inr x) => x.val
  | .inr j => ![t.joint,t.left,t.right] j

theorem label_surjective (t : TwoTopTree P) : Function.Surjective t.label := by
  intro x
  by_cases atLeft : x = t.left
  · exact ⟨.inr 1,atLeft.symm⟩
  by_cases atRight : x = t.right
  · exact ⟨.inr 2,atRight.symm⟩
  by_cases lowLeft : x ≤ t.left
  · by_cases lowRight : x ≤ t.right
    · exact ⟨.inr 0,(t.onlyJoint x lowLeft lowRight).symm⟩
    · exact ⟨.inl (.inl ⟨x,lt_of_le_of_ne lowLeft atLeft,lowRight⟩),rfl⟩
  · exact ⟨.inl (.inr ⟨x,lt_of_le_of_ne ((t.aboveEvery x).resolve_left lowLeft) atRight,lowLeft⟩),rfl⟩

theorem label_injective (t : TwoTopTree P) : Function.Injective t.label := by
  classical
  have exactLeft {x : t.Left} : x.val ≠ t.joint ∧ x.val ≠ t.left ∧ x.val ≠ t.right :=
    ⟨fun eq => x.property.2 (eq.symm ▸ t.belowRight.le),x.property.1.ne,
      fun eq => t.notRightLeft (eq ▸ x.property.1.le)⟩
  have exactRight {x : t.Right} : x.val ≠ t.joint ∧ x.val ≠ t.left ∧ x.val ≠ t.right :=
    ⟨fun eq => x.property.2 (eq.symm ▸ t.belowLeft.le),
      fun eq => t.notLeftRight (eq ▸ x.property.1.le),x.property.1.ne⟩
  have neLR : t.left ≠ t.right := fun eq => t.notLeftRight (le_of_eq eq)
  have tags : Function.Injective (![t.joint,t.left,t.right] : Fin 3 → P) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [t.belowLeft.ne,t.belowRight.ne,t.belowLeft.ne.symm,t.belowRight.ne.symm,
        neLR,neLR.symm]
  intro x y eq
  rcases x with ((l | r) | x) <;> rcases y with ((l' | r') | y)
  · exact congrArg Sum.inl (congrArg Sum.inl (Subtype.ext eq))
  · change l.val = r'.val at eq
    have le : l.val ≤ t.right := eq.symm ▸ r'.property.1.le
    exact (l.property.2 le).elim
  · fin_cases y
    · exact (exactLeft.1 eq).elim
    · exact (exactLeft.2.1 eq).elim
    · exact (exactLeft.2.2 eq).elim
  · change r.val = l'.val at eq
    have le : r.val ≤ t.left := eq.symm ▸ l'.property.1.le
    exact (r.property.2 le).elim
  · exact congrArg Sum.inl (congrArg Sum.inr (Subtype.ext eq))
  · fin_cases y
    · exact (exactRight.1 eq).elim
    · exact (exactRight.2.1 eq).elim
    · exact (exactRight.2.2 eq).elim
  · fin_cases x
    · exact (exactLeft.1 eq.symm).elim
    · exact (exactLeft.2.1 eq.symm).elim
    · exact (exactLeft.2.2 eq.symm).elim
  · fin_cases x
    · exact (exactRight.1 eq.symm).elim
    · exact (exactRight.2.1 eq.symm).elim
    · exact (exactRight.2.2 eq.symm).elim
  · exact congrArg Sum.inr (tags eq)

noncomputable def labelEquiv (t : TwoTopTree P) : ((t.Left ⊕ t.Right) ⊕ Fin 3) ≃ P :=
  Equiv.ofBijective t.label ⟨t.label_injective,t.label_surjective⟩

theorem left_nonempty (t : TwoTopTree P) (noDown : ∀ x : P, ¬ DownBeat x) : Nonempty t.Left := by
  classical
  by_contra absent
  apply noDown t.left
  refine ⟨t.joint,t.belowLeft,fun x below => ?_⟩
  by_cases toRight : x ≤ t.right
  · exact le_of_eq (t.onlyJoint x below.le toRight)
  · exact (absent ⟨⟨x,below,toRight⟩⟩).elim

theorem right_nonempty (t : TwoTopTree P) (noDown : ∀ x : P, ¬ DownBeat x) : Nonempty t.Right := by
  classical
  by_contra absent
  apply noDown t.right
  refine ⟨t.joint,t.belowRight,fun x below => ?_⟩
  by_cases toLeft : x ≤ t.left
  · exact le_of_eq (t.onlyJoint x toLeft below.le)
  · exact (absent ⟨⟨x,below,toLeft⟩⟩).elim

def swap (t : TwoTopTree P) : TwoTopTree P :=
  ⟨t.right,t.left,t.joint,t.notRightLeft,t.notLeftRight,fun x => (t.aboveEvery x).symm,
    fun x min => (t.nonminimal x min).symm,t.belowRight,t.belowLeft,fun x b a => t.onlyJoint x a b⟩

theorem ordered_tree {P : Type*} [PartialOrder P] [Finite P] (t : TwoTopTree P) :
    ∃ s : TwoTopTree P, Nat.card s.Left ≤ Nat.card s.Right := by
  by_cases ordered : Nat.card t.Left ≤ Nat.card t.Right
  · exact ⟨t,ordered⟩
  · exact ⟨t.swap,Nat.le_of_lt (Nat.lt_of_not_ge ordered)⟩

end TwoTopTree

theorem exists_two_top_tree_of_two_nonminimal {P : Type*} [PartialOrder P] [Finite P]
    (contracts : ContractibleSpace (WithUpperSet P)) (noGreatest : ∀ x : P, ¬ ∀ y : P, y ≤ x)
    (two : Nat.card {x : P // ¬ IsMin x} = 2) :
    ∃ t : TwoTopTree P, Nat.card t.Left ≤ Nat.card t.Right := by
  let e : {x : P // ¬ IsMin x} ≃ Fin 2 := (Finite.equivFinOfCardEq two)
  let a := (e.symm 0).val
  let b := (e.symm 1).val
  have twoCases (x : P) (nonMin : ¬ IsMin x) : x = a ∨ x = b := by
    let j := e ⟨x,nonMin⟩
    have base : (e.symm j).val = x := congrArg Subtype.val (e.symm_apply_apply _)
    have split : j = 0 ∨ j = 1 := by
      by_cases atZero : j.val = 0
      · exact Or.inl (Fin.ext atZero)
      · refine Or.inr (Fin.ext ?_)
        have lt := j.isLt
        change j.val = 1
        omega
    exact split.elim (fun atZero => Or.inl (by simpa [a,atZero] using base.symm))
      (fun atOne => Or.inr (by simpa [b,atOne] using base.symm))
  obtain ⟨every,notAB,notBA,maxA,maxB⟩ :=
    two_nonminimal_incomparable_of_contractible_without_greatest contracts noGreatest twoCases
  obtain ⟨c,cA,cB⟩ := two_nonminimal_share_lower_of_contractible contracts every notAB notBA
  have cNeA : c ≠ a := fun eq => notAB (eq ▸ cB)
  have cNeB : c ≠ b := fun eq => notBA (eq ▸ cA)
  let t : TwoTopTree P := ⟨a,b,c,notAB,notBA,every,twoCases,lt_of_le_of_ne cA cNeA,
    lt_of_le_of_ne cB cNeB,fun x xa xb =>
      two_nonminimal_unique_shared_lower_of_contractible contracts notAB notBA maxA maxB
        twoCases xa xb cA cB⟩
  exact t.ordered_tree

#print axioms TwoTopTree.label_injective
#print axioms exists_two_top_tree_of_two_nonminimal

end FiniteTopology.MarkedOrder.ThirteenOneSide
