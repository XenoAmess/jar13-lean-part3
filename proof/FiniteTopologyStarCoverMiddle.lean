module

public import FiniteTopologyStarCoverExtremes
public import FiniteTopologyUpperTreeBounds
public import FiniteTopologyObstructionStructure

@[expose] public section

namespace FiniteTopology.StarCover
open Topology ObstructionStructure UpperTree
universe u
set_option autoImplicit false
set_option maxHeartbeats 2900000
variable {P : Type u} [PartialOrder P] {x : P}

theorem two_below [Finite P] (off : ¬ IsMin x) (nonBeat : ¬ DownBeat x)
    (clean : NoBeat {z : P // z ≠ x}) :
    ∃ a b : {z : P // z ≠ x}, a ≠ b ∧ IsMin a ∧ IsMin b ∧ a.val < x ∧ b.val < x := by
  by_cases deep : ∃ z : {p : P // p ≠ x}, z.val < x ∧ ¬ IsMin z
  · obtain ⟨z,zx,low⟩ := deep
    obtain ⟨a,b,ne,ha,hb,az,bz⟩ := exists_two_minima_below clean low
    exact ⟨a,b,ne,ha,hb,lt_trans (show a.val < z.val from az) zx,
      lt_trans (show b.val < z.val from bz) zx⟩
  have bot (z : {p : P // p ≠ x}) (zx : z.val < x) : IsMin z :=
    Classical.byContradiction (fun hz => deep ⟨z,zx,hz⟩)
  obtain ⟨a,ax⟩ := not_isMin_iff.mp off
  have other : ∃ b, b < x ∧ ¬ b ≤ a := by
    by_contra! all
    exact nonBeat ⟨a,ax,all⟩
  obtain ⟨b,bx,ba⟩ := other
  exact ⟨⟨a,ax.ne⟩,⟨b,bx.ne⟩,fun eq => ba (congrArg Subtype.val eq).ge,
    bot _ ax,bot _ bx,ax,bx⟩

variable [Fintype P] [DecidableEq P]
set_option linter.unusedSectionVars false

theorem one_low (off : ¬ IsMin x) (nonBeat : ¬ DownBeat x)
    (clean : NoBeat {z : P // z ≠ x})
    (few : (minima {z : P // z ≠ x}).card ≤ 3) :
    ∀ p q, Outside x p → Outside x q → IsMin p → IsMin q → p = q := by
  obtain ⟨a,b,ab,ha,hb,ax,bx⟩ := two_below off nonBeat clean
  intro p q po qo hp hq
  by_contra ne
  have pa : p ≠ a := fun e => po.1 (e.symm ▸ ax.le)
  have pb : p ≠ b := fun e => po.1 (e.symm ▸ bx.le)
  have qa : q ≠ a := fun e => qo.1 (e.symm ▸ ax.le)
  have qb : q ≠ b := fun e => qo.1 (e.symm ▸ bx.le)
  let T := ({p,q,a,b} : Finset {z : P // z ≠ x})
  have sub : T ⊆ minima {z : P // z ≠ x} := by
    intro y hy
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hy
    rw [mem_minima]
    rcases hy with rfl | rfl | rfl | rfl <;> assumption
  have count : T.card = 4 := by simp [T,ne,pa,pb,qa,qb,ab]
  have := Finset.card_le_card sub
  omega

theorem one_high
    (few : (maxima P).card ≤ (ChartLifting.affected ({x} : Set P)).card + 1) :
    ∀ p q, Outside x p → Outside x q → IsMax p → IsMax q → p = q := by
  let A := ChartLifting.affected ({x} : Set P)
  have sub : A ⊆ maxima P := fun _ h => mem_maxima.mpr (ChartLifting.mem_affected.mp h).1
  have mem (p) (op : Outside x p) (hp : IsMax p) : p.val ∈ maxima P \ A := by
    apply Finset.mem_sdiff.mpr
    constructor
    · apply mem_maxima.mpr
      intro z pz
      have ne : z ≠ x := fun e => op.1 (pz.trans e.le)
      exact hp (b := ⟨z,ne⟩) pz
    · intro h
      obtain ⟨_,t,ht,tp⟩ := ChartLifting.mem_affected.mp h
      exact op.2 ((Set.mem_singleton_iff.mp ht).ge.trans tp)
  intro p q po qo hp hq
  apply Subtype.ext
  by_contra ne
  have twice := Finset.one_lt_card.mpr
    ⟨p.val,mem p po hp,q.val,mem q qo hq,ne⟩
  have count := Finset.card_sdiff_add_card_eq_card sub
  change (maxima P).card ≤ A.card + 1 at few
  omega

theorem outside_middle (weak : IsWeakPoint x) (off : ¬ IsMin x) (nonBeat : ¬ DownBeat x)
    (clean : NoBeat {z : P // z ≠ x})
    (paths : ∀ a b : {p : P // p ≠ x}, (comparabilitySetoid _).r a b)
    (few : (minima {z : P // z ≠ x}).card ≤ 3)
    (near : (maxima P).card ≤ (ChartLifting.affected ({x} : Set P)).card + 1)
    (lost : ¬ HasCategoricalOpenCover
      (WithLowerSet (IteratedSubdivision {p : P // p ≠ x} 1)) 2) :
    ∃ p, Outside x p ∧ IsMiddle p := by
  by_contra none
  apply lost (extreme_cover weak paths _ (one_low off nonBeat clean few) (one_high near))
  intro p op
  by_contra! neither
  exact none ⟨p,op,neither⟩

#print axioms two_below
#print axioms one_low
#print axioms one_high
#print axioms outside_middle
end FiniteTopology.StarCover
