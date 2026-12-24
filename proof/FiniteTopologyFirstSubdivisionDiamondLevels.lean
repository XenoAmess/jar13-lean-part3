module

public import FiniteTopologyFirstSubdivisionDiamond

@[expose] public section

namespace FiniteTopology.ChainIntervals.First
open Set Topology ObstructionStructure
universe v
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {C : Type v} [PartialOrder C]

/-- At an exterior endpoint of the edge, a witness for failure of
Crosses gives a diamond. The middle-to-middle case needs no rank
assumption and is retained explicitly. -/
theorem crossing_levels {p a : C} (pa : p ⋖ a) (fail : ¬ Crosses p a) :
    (∃ t u : C, p < t ∧ t < u ∧ a < u ∧ ¬ t ≤ a ∧ ¬ a ≤ t) ∨
    (∃ l t : C, l < p ∧ l < t ∧ t < a ∧ ¬ t ≤ p ∧ ¬ p ≤ t) ∨
    (∃ l u : C, l < p ∧ a < u) := by
  unfold Crosses at fail
  push Not at fail
  obtain ⟨l,t,u,lp,au,lt',tu,ntp,nat⟩ := fail
  have low := lt_of_le_not_ge lt' (fun e => ntp (e.trans lp))
  have high := lt_of_le_not_ge tu (fun e => nat (au.trans e))
  rcases lp.eq_or_lt with h | ltp
  · subst l
    have nta : ¬ t ≤ a := fun e => pa.2 low (lt_of_le_not_ge e nat)
    exact Or.inl ⟨t,u,low,high,lt_of_le_not_ge au (fun e => nta (tu.trans e)),nta,nat⟩
  rcases au.eq_or_lt with h | atu
  · subst u
    have npt : ¬ p ≤ t := fun e => pa.2 (lt_of_le_not_ge e ntp) high
    exact Or.inr (Or.inl ⟨l,t,ltp,low,high,ntp,npt⟩)
  · exact Or.inr (Or.inr ⟨l,u,ltp,atu⟩)

/-- The controlling set of the graph lemma can be any set containing
the internal vertices of strict triples. -/
theorem outside_separator {A : Set (BarycentricSubdivision C)}
    (pot : Potentials A) {W : Finset C}
    (mid : ∀ l p u : C, l < p → p < u → p ∈ W) :
    ∀ a b, StepEdge A a b → a ∉ W → b ∉ W → Separates (StepEdge A) a b := by
  have test {p a : C} (pa : p ⋖ a) (np : p ∉ W) (na : a ∉ W) : Crosses p a := by
    by_contra fail
    rcases crossing_levels pa fail with ⟨t,u,_,_,au,_⟩ | ⟨l,t,lp,_⟩ | ⟨l,u,lp,_⟩
    · exact na (mid p a u pa.lt au)
    · exact np (mid l p a lp pa.lt)
    · exact np (mid l p a lp pa.lt)
  intro a b edge na nb
  rcases edge.2 with up | down
  · exact unique_bridge pot up edge.1 (test up na nb)
  · exact separates_symm reverse_step
      (unique_bridge pot down (reverse_step edge).1 (test down nb na))

#print axioms crossing_levels
#print axioms outside_separator
end FiniteTopology.ChainIntervals.First
