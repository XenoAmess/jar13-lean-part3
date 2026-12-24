module

public import FiniteTopologyFirstSubdivisionDiamondLevels

@[expose] public section

namespace FiniteTopology.ChainIntervals.First
open Set Topology ObstructionStructure
universe v
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {C : Type v} [PartialOrder C]

/-- The pair of middle vertices need not itself be an antichain. -/
def TwoAbove (W : Finset C) (x : C) : Prop :=
  ∃ r ∈ W, ∃ s ∈ W, r ≠ s ∧ x < r ∧ x < s

def TwoBelow (W : Finset C) (y : C) : Prop :=
  ∃ r ∈ W, ∃ s ∈ W, r ≠ s ∧ r < y ∧ s < y

def MultipleSupport (W : Finset C) (x : C) : Prop :=
  x ∈ W ∨ TwoAbove W x ∨ TwoBelow W x

/-- Outside the specified middle set, a surviving endpoint has
at least two neighbours in that set on the appropriate side. -/
theorem multiple_hits {W : Finset C}
    (mid : ∀ l p u : C, l < p → p < u → p ∈ W)
    (p a : C) (pa : p ⋖ a) (bad : ¬ Crosses p a) :
    MultipleSupport W p ∧ MultipleSupport W a := by
  rcases crossing_levels pa bad with ⟨t,u,pt,tu,au,_,nat⟩ | ⟨l,t,lp,lt',ta,_,npt⟩ | ⟨l,u,lp,au⟩
  · have ha := mid p a u pa.lt au
    exact ⟨Or.inr (Or.inl ⟨a,ha,t,mid p t u pt tu,fun eq => nat (le_of_eq eq),pa.lt,pt⟩),Or.inl ha⟩
  · have hp := mid l p a lp pa.lt
    exact ⟨Or.inl hp,Or.inr (Or.inr ⟨p,hp,t,mid l t a lt' ta,fun eq => npt (le_of_eq eq),pa.lt,ta⟩)⟩
  · exact ⟨Or.inl (mid l p a lp pa.lt),Or.inl (mid p a u pa.lt au)⟩

/-- Every lower multiple vertex precedes every upper multiple
vertex. No assumption about an intervening rank is needed. -/
theorem multiples_compare {W : Finset C} (size : W.card ≤ 3)
    {x y : C} (low : TwoAbove W x) (high : TwoBelow W y) : x < y := by
  classical
  obtain ⟨a,ha,b,hb,ab,xa,xb⟩ := low
  obtain ⟨c,hc,d,hd,cd,cy,dy⟩ := high
  by_contra bad
  have ac : a ≠ c := fun eq => bad (xa.trans (eq.symm ▸ cy))
  have ad : a ≠ d := fun eq => bad (xa.trans (eq.symm ▸ dy))
  have bc : b ≠ c := fun eq => bad (xb.trans (eq.symm ▸ cy))
  have bd : b ≠ d := fun eq => bad (xb.trans (eq.symm ▸ dy))
  have sub : ({a,b,c,d} : Finset C) ⊆ W := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have wrong := (Finset.card_le_card sub).trans size
  simp [ab,ac,ad,bc,bd,cd] at wrong

#print axioms multiple_hits
#print axioms multiples_compare
end FiniteTopology.ChainIntervals.First
