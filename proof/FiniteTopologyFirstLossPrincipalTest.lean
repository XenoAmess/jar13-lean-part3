module

public import FiniteTopologyFirstLossSplitting
public import FiniteTopologyCertificate

@[expose] public section

namespace FiniteTopology.FirstLossMatrix
open FirstLossTriples
set_option autoImplicit false
set_option maxHeartbeats 4600000
universe u
variable {Y : Type u} [PartialOrder Y] {d u : Rows} {i j k : Nat}

def get (r : Rows) (p : Nat) : Nat := (r[p]?).getD 0

def bit (r : Rows) (p q : Nat) : Bool := (get r p).testBit q

def Represents (f : Y ≃ Fin 12) (r : Rows) : Prop :=
  ∀ x y, bit r (f x) (f y) = true ↔ y ≤ x

def bounded (r : Rows) : Bool := r.length == 12 && r.all fun m => decide (m < 4096)

def transpose (d u : Rows) : Bool :=
  (List.range 12).all fun p => (List.range 12).all fun q => bit d p q == bit u q p

def shape (d u : Rows) : Bool := bounded d && (bounded u && transpose d u)

def occurs (r : Rows) (p q : Nat) : Bool :=
  !(bit r p q) && !(bit r q p) && r.contains (get r p &&& get r q)

variable {f : Y ≃ Fin 12}
theorem opposite (rep : Represents f d) (swap : transpose d u = true) :
    Represents (Y := Yᵒᵈ) f u := by
  intro x y
  have same := List.all_eq_true.mp (List.all_eq_true.mp swap _ (List.mem_range.mpr (f y).isLt))
    _ (List.mem_range.mpr (f x).isLt)
  have eq : bit d (f y) (f x) = bit u (f x) (f y) := beq_iff_eq.mp same
  exact (congrArg (· = true) eq.symm).to_iff.trans (rep y x)

theorem principal (small : bounded d = true) (rep : Represents f d)
    {a b m : Y} (ma : m ≤ a) (mb : m ≤ b) (greatest : ∀ z, z ≤ a → z ≤ b → z ≤ m) :
    get d (f a) &&& get d (f b) = get d (f m) := by
  obtain ⟨size,all⟩ := Bool.and_eq_true_iff.mp small
  have inside (x : Y) : (f x).val < d.length := by
    rw [beq_iff_eq.mp size]
    exact (f x).isLt
  have value (x : Y) : get d (f x) ∈ d := by
    unfold get
    rw [List.getElem?_eq_getElem (inside x)]
    exact List.getElem_mem _
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 12
  · obtain ⟨z,eq⟩ := f.surjective ⟨i,hi⟩
    have toI : (f z).val = i := congrArg Fin.val eq
    rw [← toI]
    apply Bool.eq_iff_iff.mpr
    change (bit d (f a) (f z) && bit d (f b) (f z)) = true ↔ bit d (f m) (f z) = true
    rw [Bool.and_eq_true_iff,rep,rep,rep]
    exact ⟨fun h => greatest z h.1 h.2,fun h => ⟨h.trans ma,h.trans mb⟩⟩
  · have gone (x : Y) : (get d (f x)).testBit i = false := by
      have h : get d (f x) < 2^12 := of_decide_eq_true (List.all_eq_true.mp all _ (value x))
      exact Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)))
    rw [gone,gone,gone]
    rfl

theorem found (small : bounded d = true) (rep : Represents f d)
    {a b m : Y} (ab : ¬ a ≤ b) (ba : ¬ b ≤ a)
    (ma : m ≤ a) (mb : m ≤ b) (greatest : ∀ z, z ≤ a → z ≤ b → z ≤ m) :
    occurs d (f a) (f b) = true := by
  have dim : d.length = 12 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp small).1
  have index : (f m).val < d.length := dim.symm ▸ (f m).isLt
  have member : get d (f m) ∈ d := by
    unfold get
    rw [List.getElem?_eq_getElem index]
    exact List.getElem_mem _
  unfold occurs
  rw [principal small rep ma mb greatest]
  have h : bit d (f a) (f b) = false := Bool.eq_false_iff.mpr (fun v => ba ((rep a b).mp v))
  have g : bit d (f b) (f a) = false := Bool.eq_false_iff.mpr (fun v => ab ((rep b a).mp v))
  rw [h,g,List.contains_iff_mem.mpr member]
  rfl

theorem hit_swap : occurs d i j = occurs d j i := by
  unfold occurs
  rw [Bool.and_comm (!(bit d i j)),Nat.and_comm (get d i)]

def noPair (r : Rows) : Bool :=
  (List.range 12).all fun q => (List.range q).all fun p => !(occurs r p q)

def direct (d u : Rows) : Bool := shape d u && noPair d && noPair u

theorem no_pair (small : bounded d = true) (rep : Represents f d) (h : noPair d = true) :
    PairTest Y := by
  intro a b m ab ba ma mb last
  have hit := found small rep ab ba ma mb last
  have different : (f a).val ≠ (f b).val := fun h => ab (f.injective (Fin.ext h)).le
  have off (i j : Nat) (lt : i < j) (hj : j < 12) : occurs d i j ≠ true := by
    have row := List.all_eq_true.mp h j (List.mem_range.mpr hj)
    have neg := List.all_eq_true.mp row i (List.mem_range.mpr lt)
    intro eq
    rw [eq] at neg
    exact Bool.false_ne_true neg
  rcases lt_or_gt_of_ne different with lt | gt
  · exact False.elim (off _ _ lt (f b).isLt hit)
  · exact False.elim (off _ _ gt (f a).isLt (hit_swap.trans hit))

theorem pair_tests (rep : Represents f d) (h : direct d u = true) :
    PairTest Y ∧ PairTest Yᵒᵈ := by
  simp only [direct,shape,Bool.and_eq_true_iff] at h
  exact ⟨no_pair h.1.1.1 rep h.1.2,
    no_pair (Y := Yᵒᵈ) (f := f) h.1.1.2.1 (opposite (Y := Y) rep h.1.1.2.2) h.2⟩

#print axioms no_pair
#print axioms pair_tests
#print axioms opposite
#print axioms principal
#print axioms found
#print axioms hit_swap
end FiniteTopology.FirstLossMatrix