module

public import FiniteTopologyFirstLossPrincipalTest

@[expose] public section

namespace FiniteTopology.FirstLossMatrix
open FirstLossTriples
set_option autoImplicit false
set_option maxHeartbeats 4800000
universe w
variable {Y : Type w} [PartialOrder Y] {f : Y ≃ Fin 12} {d u r : Rows}

def other (d : Rows) (i v : Nat) : Bool := !bit d v i || bit d i v

def admissible (d : Rows) (a b c v : Nat) : Bool :=
  other d a v && other d b v && other d c v

def excludes (d u r : Rows) (i v q : Nat) : Bool :=
  bit r q q && q != i &&
    ((bit d i q && (get r q &&& get d v) == 0) ||
      (bit u i q && (get r q &&& get u v) == 0))

def maintained (d u r : Rows) (i v : Nat) : Bool :=
  !bit r i i || bit r i v || (get r i &&& (get d v ||| get u v)) == 0 ||
    (List.range 12).any (excludes d u r i v)

def box (d u : Rows) (a b c : Nat) (r : Rows) : Bool :=
  ((List.range 12).all fun i => !bit r i i || bit d a i || bit d b i || bit d c i) &&
  (List.range 12).all fun v => !admissible d a b c v ||
    (((List.range 12).any fun i => bit r i i && !bit r i v) &&
    (List.range 12).all fun i => maintained d u r i v)

theorem intersects {l m i : Nat} (a : l.testBit i = true) (b : m.testBit i = true) :
    l &&& m ≠ 0 := by
  intro eq
  have yes := congrArg (fun n : Nat => n.testBit i) eq
  change (l &&& m).testBit i = (0 : Nat).testBit i at yes
  simp only [Nat.testBit_and,a,b,Bool.true_and] at yes
  exact Bool.false_ne_true ((Nat.testBit_lt_two_pow (show 0 < 2^i from Nat.two_pow_pos i)).symm.trans yes.symm)

theorem witnessed (rep : Represents f d) (rev : Represents (Y := Yᵒᵈ) f u)
    {a b c : Y} (ok : box d u (f a) (f b) (f c) r = true) :
    Obstructs a b c := by
  let ix (x : Y) := (f x).val
  have right (x y : Y) : bit u (ix x) (ix y) = true ↔ x ≤ y := rev x y
  have left (x y : Y) : bit d (ix x) (ix y) = true ↔ y ≤ x := rep x y
  have member (x : Y) : ix x ∈ List.range 12 := List.mem_range.mpr (f x).isLt
  have point (i : Nat) (h : i ∈ List.range 12) : ∃ x, ix x = i := by
    obtain ⟨x,eq⟩ := f.surjective ⟨i,List.mem_range.mp h⟩
    exact ⟨x,congrArg Fin.val eq⟩
  have keep (x v : Y) (h : ¬ x < v) : other d (ix x) (ix v) = true := by
    apply Bool.or_eq_true_iff.mpr
    by_cases le : x ≤ v
    · exact Or.inr ((left x v).mpr (Classical.byContradiction fun ne => h (lt_of_le_not_ge le ne)))
    · have bad : bit d (ix v) (ix x) = false := Bool.eq_false_iff.mpr (fun q => le ((left v x).mp q))
      exact Or.inl (by rw [bad]; rfl)
  obtain ⟨sup,blocked⟩ := Bool.and_eq_true_iff.mp ok
  have restrict (v : Y) :=
    List.all_eq_true.mp blocked (ix v) (member v)
  let T (i : Y) : Prop := bit r (ix i) (ix i) = true
  let M (i v : Y) : Prop := bit r (ix i) (ix v) = true
  let _ : Finite Y := Finite.of_injective f f.injective
  apply of_boxes T M
  · intro i ti
    change bit r (ix i) (ix i) = true at ti
    have cert := List.all_eq_true.mp sup _ (member i)
    change (!bit r (ix i) (ix i) || bit d (ix a) (ix i) || bit d (ix b) (ix i) ||
      bit d (ix c) (ix i)) = true at cert
    rw [ti] at cert
    simp only [Bool.not_true,Bool.false_or,Bool.or_eq_true_iff,left] at cert
    exact cert.elim (fun h => h.imp_right Or.inl) (fun h => Or.inr (Or.inr h))
  · exact fun _ ti => ti
  · intro v h
    have yes : admissible d (f a) (f b) (f c) (ix v) = true :=
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨keep a v h.1,keep b v h.2.1⟩,keep c v h.2.2⟩
    have cert := restrict v
    rw [yes,Bool.not_true,Bool.false_or] at cert
    obtain ⟨i,mem,z⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp cert).1
    obtain ⟨x,rfl⟩ := point i mem
    obtain ⟨ti,out⟩ := Bool.and_eq_true_iff.mp z
    exact ⟨x,ti,fun bad => by change bit r (ix x) (ix v) = true at bad; rw [bad] at out; exact Bool.false_ne_true out⟩
  · rintro i ti v h ⟨z,mz,cmp⟩ sealedSet
    have yes : admissible d (f a) (f b) (f c) (ix v) = true :=
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨keep a v h.1,keep b v h.2.1⟩,keep c v h.2.2⟩
    have cert := restrict v
    rw [yes,Bool.not_true,Bool.false_or] at cert
    have step := List.all_eq_true.mp (Bool.and_eq_true_iff.mp cert).2 _ (member i)
    change bit r (ix i) (ix i) = true at ti
    unfold maintained at step
    rw [ti,Bool.not_true,Bool.false_or] at step
    have near : (get r (ix i) &&& (get d (ix v) ||| get u (ix v))) ≠ 0 := by
      apply intersects (i := ix z) mz
      rw [Nat.testBit_or]
      exact Bool.or_eq_true_iff.mpr (cmp.imp (left v z).mpr (right v z).mpr)
    rcases Bool.or_eq_true_iff.mp step with done | check
    · exact (Bool.or_eq_true_iff.mp done).resolve_right (fun eq => near (beq_iff_eq.mp eq))
    obtain ⟨q,mem,hq⟩ := List.any_eq_true.mp check
    obtain ⟨y,rfl⟩ := point q mem
    obtain ⟨t,dead⟩ := Bool.and_eq_true_iff.mp hq
    obtain ⟨ty,diff⟩ := Bool.and_eq_true_iff.mp t
    have ne : y ≠ i := fun e => (bne_iff_ne.mp diff) (congrArg ix e)
    obtain ⟨down,up⟩ := sealedSet y ty ne
    rcases Bool.or_eq_true_iff.mp dead with downwards | upwards
    · obtain ⟨edge,empty⟩ := Bool.and_eq_true_iff.mp downwards
      obtain ⟨w,mw,le⟩ := down ((left i y).mp edge)
      exact False.elim (intersects (i := ix w) mw ((left v w).mpr le) (beq_iff_eq.mp empty))
    · obtain ⟨edge,empty⟩ := Bool.and_eq_true_iff.mp upwards
      obtain ⟨w,mw,le⟩ := up ((right i y).mp edge)
      exact False.elim (intersects (i := ix w) mw ((right v w).mpr le) (beq_iff_eq.mp empty))

#print axioms intersects
#print axioms witnessed
end FiniteTopology.FirstLossMatrix