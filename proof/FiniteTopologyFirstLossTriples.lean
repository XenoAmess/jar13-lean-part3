module

public import FiniteTopologyFirstLossMeetCriterion

@[expose] public section

namespace FiniteTopology.FirstLossTriples
open Topology MaximalLowerHull
set_option autoImplicit false
set_option maxHeartbeats 4500000
universe u v
variable {Y : Type u} [PartialOrder Y]

def Forced (a b c z : Y) : Prop := z ≤ a ∨ z ≤ b ∨ z ≤ c

def Possible (a b c z : Y) : Prop := ¬ a < z ∧ ¬ b < z ∧ ¬ c < z

/-- Rule out all intermediate contractible subspaces at once. -/
def Obstructs (a b c : Y) : Prop :=
  ∀ S : Y → Prop, (∀ z, Forced a b c z → S z) →
    (∀ z, S z → Possible a b c z) → ¬ ContractibleSpace (WithUpperSet {z : Y // S z})

def PairTest (P : Type u) [PartialOrder P] : Prop :=
  ∀ a b m : P, ¬ a ≤ b → ¬ b ≤ a → m ≤ a → m ≤ b →
    (∀ z, z ≤ a → z ≤ b → z ≤ m) →
    ∃ j : P, a ≤ j ∧ b ≤ j ∧ (∀ z, a ≤ z → b ≤ z → j ≤ z) ∧
      ∀ c : P, ¬ a ≤ c → ¬ b ≤ c → ¬ c ≤ j → Obstructs a b c

def HasSupremum (S : Y → Prop) : Prop :=
  ∃ j : Y, (∀ z, S z → z ≤ j) ∧ ∀ v : Y, (∀ z, S z → z ≤ v) → j ≤ v

/-- A minimum-cardinality exception would have two maximal points
with a meet. A third maximal point outside their join is impossible. -/
theorem supremum [Finite Y] (test : PairTest Y) {A : Y → Prop}
    (lower : ∀ {x y}, x ≤ y → A y → A x)
    (null : ContractibleSpace (WithUpperSet {x : Y // A x})) :
    HasSupremum A := by
  classical
  suffices small : ∀ n : Nat, ∀ (S : Y → Prop) [Fintype {z : Y // S z}],
      Fintype.card {z : Y // S z} ≤ n →
      (∀ {x y}, x ≤ y → S y → S x) →
      ContractibleSpace (WithUpperSet {z : Y // S z}) → HasSupremum S by
    let _ := Fintype.ofFinite {z : Y // A z}
    exact small _ A le_rfl lower null
  intro n
  induction n with
  | zero =>
    intro S fin bound _ h
    let _ := h
    obtain ⟨p⟩ : Nonempty (WithUpperSet {z : Y // S z}) := inferInstance
    exact False.elim ((Nat.not_lt.mpr bound) (Fintype.card_pos_iff.mpr ⟨p.ofUpperSet⟩))
  | succ n ih =>
    intro S fin bound down h
    let R := {z : Y // S z}
    let _ := h
    obtain ⟨p⟩ : Nonempty (WithUpperSet R) := inferInstance
    have above (z : R) : ∃ a : R, z ≤ a ∧ IsMax a := by
      obtain ⟨a,le,top⟩ := (Set.toFinite (Set.Ici z)).exists_maximal ⟨z,le_rfl⟩
      exact ⟨a,le,fun _ t => top (le_trans le t) t⟩
    obtain ⟨i,_,mi⟩ := above p.ofUpperSet
    by_cases top : ∀ z : R, z ≤ i
    · exact ⟨i.val,fun z hz => top ⟨z,hz⟩,fun v upper => upper _ i.property⟩
    obtain ⟨z,zi⟩ := not_forall.mp top
    obtain ⟨j,zj,mj⟩ := above z
    have ne : i ≠ j := fun e => zi (zj.trans e.ge)
    obtain ⟨a,b,ma,mb,ab,sub⟩ := contractible_overlap mi mj ne h
    have left : ¬ a ≤ b := fun e => ab (le_antisymm e (ma e))
    have right : ¬ b ≤ a := fun e => ab (le_antisymm (mb e) e)
    let T (w : Y) := w ≤ a.val ∧ w ≤ b.val
    let C := {w : Y // T w}
    let f (w : C) : R := ⟨w.val,down w.property.1 a.property⟩
    let e : C ≃o Common a b := {
      toFun := fun w => ⟨f w,w.property⟩
      invFun := fun w => ⟨w.val.val,w.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
    let _ := Fintype.ofFinite {z : Y // T z}
    have smaller : Fintype.card C ≤ n := by
      have inj : Function.Injective f := fun _ _ eq => Subtype.ext (congrArg (fun z : R => z.val) eq)
      have misses : ¬ Function.Surjective f := by
        intro onto
        obtain ⟨w,eq⟩ := onto a
        exact left (eq.ge.trans (show f w ≤ b from w.property.2))
      exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
        (Fintype.card_lt_of_injective_not_surjective f inj misses) bound)
    obtain ⟨m,le,least⟩ := ih T smaller
      (fun xy hy => ⟨xy.trans hy.1,xy.trans hy.2⟩)
      ((upperSetHomeomorph e).contractibleSpace_iff.mpr sub)
    obtain ⟨t,atop,btop,first,barrier⟩ := test a.val b.val m left right
      (least a.val (fun _ w => w.1)) (least b.val (fun _ w => w.2))
      (fun w wa wb => le w ⟨wa,wb⟩)
    refine ⟨t,?_,fun v upper => first v (upper _ a.property) (upper _ b.property)⟩
    intro y sy
    obtain ⟨c,yc,mc⟩ := above ⟨y,sy⟩
    apply le_trans (show y ≤ c.val from yc)
    by_contra ct
    apply barrier c.val (fun ac => ct ((show c.val ≤ a.val from ma ac).trans atop))
      (fun bc => ct ((show c.val ≤ b.val from mb bc).trans btop)) ct S _ _ h
    · intro w hw
      rcases hw with wa | wb | wc
      · exact down wa a.property
      · exact down wb b.property
      · exact down wc c.property
    · intro w sw
      let r : R := ⟨w,sw⟩
      exact ⟨fun lt => lt.not_ge (ma (show a ≤ r from lt.le)),
        fun lt => lt.not_ge (mb (show b ≤ r from lt.le)),
        fun lt => lt.not_ge (mc (show c ≤ r from lt.le))⟩

#print axioms supremum
end FiniteTopology.FirstLossTriples