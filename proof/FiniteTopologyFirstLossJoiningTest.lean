module

public import FiniteTopologyFirstLossMatrixBoxes

@[expose] public section

namespace FiniteTopology.FirstLossMatrix
open FirstLossTriples
set_option autoImplicit false
set_option maxHeartbeats 5600000
universe w
variable {Y : Type w} [PartialOrder Y] {f : Y ≃ Fin 12} {d u : Rows}

abbrev Evidence := List (Nat × Nat × Nat × Rows)

def handles (d u : Rows) (e : Evidence) (i j t c : Nat) : Bool :=
  bit d c i || bit d c j || bit d t c ||
    e.any fun w => ((w.1 == i && w.2.1 == j) || (w.1 == j && w.2.1 == i)) &&
      w.2.2.1 == c && box d u i j c w.2.2.2

def certified (d u : Rows) (e : Evidence) : Bool :=
  (List.range 12).all fun i => (List.range 12).all fun j => !occurs d i j ||
    (List.range 12).any fun t => (get u i &&& get u j) == get u t &&
      (List.range 12).all (handles d u e i j t)

def passing (d u : Rows) (lower upper : Evidence) : Bool :=
  shape d u && certified d u lower && certified u d upper

theorem joined (rep : Represents f d) (rev : Represents (Y := Yᵒᵈ) f u)
    (small : bounded d = true) {e : Evidence} (pass : certified d u e = true) :
    PairTest Y := by
  intro a b m ab ba ma mb greatest
  have hit := found small rep ab ba ma mb greatest
  have both := List.all_eq_true.mp (List.all_eq_true.mp pass _ (List.mem_range.mpr (f a).isLt))
    _ (List.mem_range.mpr (f b).isLt)
  rw [hit,Bool.not_true,Bool.false_or] at both
  obtain ⟨t,mem,props⟩ := List.any_eq_true.mp both
  obtain ⟨j,tj⟩ := f.surjective ⟨t,List.mem_range.mp mem⟩
  have index : (f j).val = t := congrArg Fin.val tj
  rw [← index] at props
  obtain ⟨eq,pairs⟩ := Bool.and_eq_true_iff.mp props
  have bound (y : Y) : a ≤ y ∧ b ≤ y ↔ j ≤ y := by
    have left (p q : Y) : bit u (f p) (f q) = true ↔ p ≤ q := rev p q
    rw [← left,← left,← left,← Bool.and_eq_true_iff]
    unfold bit
    rw [← Nat.testBit_and,beq_iff_eq.mp eq]
  obtain ⟨aj,bj⟩ := (bound j).mpr le_rfl
  refine ⟨j,aj,bj,fun y ay by' => (bound y).mp ⟨ay,by'⟩,?_⟩
  intro c ac bc cj
  have route := List.all_eq_true.mp pairs _ (List.mem_range.mpr (f c).isLt)
  unfold handles at route
  rcases Bool.or_eq_true_iff.mp route with short | long
  · simp only [Bool.or_eq_true_iff,rep c a,rep c b,rep j c,ac,bc,cj,or_self] at short
  obtain ⟨w,_,yes⟩ := List.any_eq_true.mp long
  exact witnessed (Y := Y) (f := f) rep rev (Bool.and_eq_true_iff.mp yes).2

theorem both_sides (rep : Represents f d)
    {lower upper : Evidence} (h : passing d u lower upper = true) :
    PairTest Y ∧ PairTest Yᵒᵈ := by
  simp only [passing,shape,Bool.and_eq_true_iff] at h
  have rev := opposite (Y := Y) rep h.1.1.2.2
  exact ⟨joined (Y := Y) (f := f) rep rev h.1.1.1 h.1.2,
    joined (Y := Yᵒᵈ) (f := f) rev rep h.1.1.2.1 h.2⟩

#print axioms joined
#print axioms both_sides
end FiniteTopology.FirstLossMatrix