module

public import FiniteTopologyRiseTightSlide
import all FiniteTopologyModernSharpDropProof

@[expose] public section

namespace FiniteTopology.RiseTight
open Set Topology ContinuousMap ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {P : Type u} [PartialOrder P] [Finite P] {x : P}
variable {C : Type v} [PartialOrder C]

/-- The obstruction comes from the traces on the three middle vertices.
All lower and upper supports may have arbitrary cardinality. -/
theorem split_obstruction (d : WeakDeletionOrderRetract x C) (weak : IsWeakPoint x)
    {r m i j a b : C} (mm : IsMiddle m) (im : IsMiddle i) (jm : IsMiddle j)
    (mj : m ≠ j) (ij : i ≠ j)
    (mids : ∀ {z : C}, IsMiddle z → z = m ∨ z = i ∨ z = j)
    (anti : ∀ {p q : C}, IsMiddle p → IsMiddle q → ¬ p < q)
    (bottom : ∀ z : C, z < i → z < j → ¬ z < m)
    (top : ∀ z : C, i < z → j < z → ¬ m < z)
    (ri : r < i) (rj : r < j) (ma : m < a) (mb : m < b)
    (ia : i < a) (notIB : ¬ i ≤ b) (jb : j < b)
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (d.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (d.toSource b) ∈ U) : ¬ IsCategoricalOpen U := by
  classical
  have inJ : ¬ i ≤ j := fun h => anti im jm (lt_of_le_of_ne h ij)
  have mnJ : ¬ m ≤ j := fun h => anti mm jm (lt_of_le_of_ne h mj)
  let w (s t : C) : ZMod 2 :=
    if s = t then 0
    else if (s < i ∧ s < j) ∧ i ≤ t then 1
    else if (s ≤ j ∧ ¬ s < i) ∧ (i < t ∧ j < t) then 1 else 0
  have triangle {s z t : C} (sz : s < z) (zt : z < t) : w s z + w z t = w s t := by
    have zm : IsMiddle z := ⟨fun h => h.not_lt sz,fun h => h.not_lt zt⟩
    have st := (sz.trans zt).ne
    rcases mids zm with rfl|rfl|rfl
    · have start : ¬ (s < i ∧ s < j) := fun h => bottom s h.1 h.2 sz
      have finish : ¬ (i < t ∧ j < t) := fun h => top t h.1 h.2 zt
      simp [w,sz.ne,zt.ne,st,start,finish,anti im mm,anti mm im,mnJ]
    · by_cases sj : s < j <;> simp [w,sz.ne,zt.ne,st,sz,sj,inJ,zt.le]
    · have iff' : i ≤ t ↔ i < t :=
        ⟨fun h => lt_of_le_of_ne h (fun g => anti jm im (g.symm ▸ zt)),le_of_lt⟩
      by_cases si : s < i <;> simp [w,sz.ne,zt.ne,st,si,sz,sz.le,zt,anti jm im,inJ,iff']
  let c : BinaryOneCocycle C := ⟨w, fun {_ _ _} le le' => by
    rcases lt_or_eq_of_le le with h | rfl
    · rcases lt_or_eq_of_le le' with hp | rfl
      · exact triangle h hp
      · simp [w]
    · simp [w]⟩
  intro categorical
  obtain ⟨extension, agrees⟩ := WeakDeletionOrderRetract.liftOne d weak c
  have ra := ri.trans ia
  have rb := rj.trans jb
  have zero := categoricalOpen_rectangle_eq_zero extension.weight (fun {_ _ _} => extension.triangle)
    categorical ha hb (d.toSource.monotone ra.le) (d.toSource.monotone rb.le)
      (d.toSource.monotone ma.le) (d.toSource.monotone mb.le)
  have one : rectangle c.weight r m a b = 1 := by
    simp [rectangle,c,w,ra.ne,rb.ne,ma.ne,mb.ne,ri,rj,ia.le,notIB,mnJ,anti mm im]
  have ident : rectangle extension.weight (d.toSource r) (d.toSource m)
      (d.toSource a) (d.toSource b) = rectangle c.weight r m a b := by
    simp only [rectangle,agrees]
  rw [ident,one] at zero
  exact one_ne_zero zero

#print axioms split_obstruction
end FiniteTopology.RiseTight
