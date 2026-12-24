module

public import FiniteTopologyLS
public import FiniteTopologyLSCupSquare
public import FiniteTopologyLSWeakDeletionHighTargetAntichainBridges
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyModernSharpDropProof
import all FiniteTopologyModernSharpDropProof
public import FiniteTopologyStructure
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u v

/-- An isolated common minimum and the lower ideal of one common middle
point can be moved along a bridge that covers representatives in both parts. -/
theorem isCategoricalOpen_pair_union_of_common_middle_and_isolated_minimum_bridge
    {C : Type u} [PartialOrder C] [Finite C] {a b m r p i j t : C}
    (rm : IsMin r) (notRM : ¬ r ≤ m)
    (mA : m ≤ a) (mB : m ≤ b) (rA : r ≤ a) (rB : r ≤ b)
    (common : ∀ z, z ≤ a → z ≤ b → z ≤ m ∨ z = r)
    (pM : p ≤ m) (pI : p ≤ i) (pJ : p ≤ j) (rI : r ≤ i) (rJ : r ≤ j)
    (iA : i ≤ a) (jB : j ≤ b) (iT : i ≤ t) (jT : j ≤ t) :
    IsCategoricalOpen {z : WithLowerSet C | z.ofLowerSet ≤ a ∨ z.ofLowerSet ≤ b} := by
  classical
  let D := {z : C // z ≤ a ∧ z ≤ b}
  have same {x y : D} (xy : x ≤ y) : x.val = r ↔ y.val = r := by
    have le : x.val ≤ y.val := xy
    constructor
    · intro xr
      rcases common y.val y.property.1 y.property.2 with ym | yr
      · exact (notRM (xr ▸ le.trans ym)).elim
      · exact yr
    · intro yr
      have leR : x.val ≤ r := yr ▸ le
      exact le_antisymm leR (rm leR)
  let move (v : C) : D →o C :=
    ⟨fun z => if z.val = r then r else v, fun _ _ xy => by simp [same xy]⟩
  have move_apply (v : C) (z : D) : move v z = (if z.val = r then r else v) := rfl
  apply isCategoricalOpen_pair_union_of_common_lower_deformation_bridge
    (move p) (move m) ?_ ?_ ?_ ?_ ?_ ?_ iA jB iT jT
  · intro z
    rcases common z.val z.property.1 z.property.2 with zm | zr
    · have zr : z.val ≠ r := fun eq => notRM (eq ▸ zm)
      simpa [move_apply,zr] using zm
    · simp [move_apply,zr]
  · intro z
    by_cases zr : z.val = r <;> simp [move_apply,zr,pM]
  all_goals
    intro z
    by_cases zr : z.val = r <;> simp [move_apply,zr,mA,mB,rA,rB,pI,pJ,rI,rJ]

/-- For the three distinct two-minimum support patterns, a specific binary
one cocycle detects the rectangle of the two tips if no tip covers all
three middle points. -/
theorem WeakDeletionOrderRetract.not_categoricalOpen_three_distinct_support_rectangle
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] (d : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x)
    {p q r m i j a b : C} (pm : IsMin p) (qm : IsMin q) (rm : IsMin r)
    (pM : p < m) (qM : q < m) (notRM : ¬ r < m)
    (pI : p < i) (rI : r < i) (notQI : ¬ q < i)
    (rJ : r < j) (notPJ : ¬ p < j)
    (mm : IsMiddle m) (im : IsMiddle i) (jm : IsMiddle j)
    (mins : ∀ {z}, IsMin z → z = p ∨ z = q ∨ z = r)
    (mids : ∀ {z}, IsMiddle z → z = m ∨ z = i ∨ z = j)
    (anti : ∀ {u v : C}, IsMiddle u → IsMiddle v → ¬ u < v)
    (noFull : ∀ z : C, i < z → j < z → ¬ m < z)
    (bm : IsMax b) (ma : m < a) (mb : m < b)
    (ia : i < a) (jb : j < b) (notJA : ¬ j < a) (notIB : ¬ i < b)
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (d.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (d.toSource b) ∈ U) : ¬ IsCategoricalOpen U := by
  classical
  have pq : p ≠ q := fun eq => notQI (eq ▸ pI)
  have rp : r ≠ p := fun eq => notRM (eq.symm ▸ pM)
  have rq : r ≠ q := fun eq => notRM (eq.symm ▸ qM)
  have mi : m ≠ i := fun eq => notRM (eq.symm ▸ rI)
  have mj : m ≠ j := fun eq => notRM (eq.symm ▸ rJ)
  have ij : i ≠ j := fun eq => notPJ (eq ▸ pI)
  have rne {z : C} (zm : IsMiddle z) : z ≠ r := fun eq => zm.1 (eq.symm ▸ rm)
  have qne {z : C} (zm : IsMiddle z) : z ≠ q := fun eq => zm.1 (eq.symm ▸ qm)
  let w (s t : C) : ZMod 2 :=
    if s = t then 0
    else if s = r ∧ (t = i ∨ i < t) then 1
    else if (s = q ∨ s = j) ∧ (i < t ∧ j < t) then 1 else 0
  have strictTriangle {s z t : C} (sz : s < z) (zt : z < t) : w s z + w z t = w s t := by
    have zm : IsMiddle z := ⟨fun h => h.not_lt sz,fun h => h.not_lt zt⟩
    have sm : IsMin s := Classical.byContradiction fun notMin =>
      anti ⟨notMin,fun h => h.not_lt sz⟩ zm sz
    have nsj : s ≠ j := fun e => jm.1 (e ▸ sm)
    have neST := (sz.trans zt).ne
    cases mids zm with
    | inl eq =>
      subst z
      have nsr : s ≠ r := fun eq => notRM (eq ▸ sz)
      have noBoth : ¬ (i < t ∧ j < t) := fun h => noFull t h.1 h.2 zt
      simp [w,sz.ne,zt.ne,neST,nsr,rne mm,qne mm,mj,anti im mm,noBoth]
    | inr disj =>
      cases disj with
      | inl eq =>
        subst z
        have nsq : s ≠ q := fun e => notQI (e ▸ sz)
        by_cases sr : s = r
        · subst s
          simp [w,rI.ne,(rI.trans zt).ne,zt.ne,rne im,qne im,ij,zt,nsq,nsj,anti im im]
        · simp [w,sz.ne,zt.ne,neST,rne im,qne im,ij,zt,nsq,nsj,sr,anti im im]
      | inr eq =>
        subst z
        by_cases it : i < t
        · rcases mins sm with sp | sq | sr
          · exact (notPJ (sp ▸ sz)).elim
          · subst s
            simp [w,sz.ne,zt.ne,neST,rq.symm,rne jm,qne jm,it,zt,ij.symm,anti im jm]
          · subst s
            simp [w,sz.ne,zt.ne,neST,rq,rne jm,qne jm,it,zt,ij.symm,anti im jm]
        · simp [w,sz.ne,zt.ne,neST,rne jm,it,ij.symm,anti im jm,
            show t ≠ i from fun eq => anti jm im (eq ▸ zt)]
  let c : BinaryOneCocycle C := ⟨w, fun {_ _ _} le le' => by
    rcases lt_or_eq_of_le le with h | rfl
    · rcases lt_or_eq_of_le le' with hp | rfl
      · exact strictTriangle h hp
      · simp [w]
    · simp [w]⟩
  intro categorical
  obtain ⟨extension, agrees⟩ := WeakDeletionOrderRetract.liftOne d weak c
  have rA := rI.trans ia
  have rB := rJ.trans jb
  have pA := pM.trans ma
  have pB := pM.trans mb
  have zero := categoricalOpen_rectangle_eq_zero extension.weight (fun {_ _ _} => extension.triangle)
    categorical ha hb (d.toSource.monotone rA.le) (d.toSource.monotone rB.le)
      (d.toSource.monotone pA.le) (d.toSource.monotone pB.le)
  have bNeI : b ≠ i := fun eq => im.2 (eq ▸ bm)
  have one : rectangle c.weight r p a b = 1 := by
    simp [rectangle,c,w,rA.ne,rB.ne,pA.ne,pB.ne,ia,notIB,notJA,bNeI,pq,rp.symm,notPJ,
      show p ≠ j from fun eq => jm.1 (eq ▸ pm)]
  have ident : rectangle extension.weight (d.toSource r) (d.toSource p) (d.toSource a) (d.toSource b) =
      rectangle c.weight r p a b := by simp only [rectangle,agrees]
  rw [ident,one] at zero
  exact one_ne_zero zero

end FiniteTopology

#print axioms FiniteTopology.isCategoricalOpen_pair_union_of_common_middle_and_isolated_minimum_bridge
#print axioms FiniteTopology.WeakDeletionOrderRetract.not_categoricalOpen_three_distinct_support_rectangle
