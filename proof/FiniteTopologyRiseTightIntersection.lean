module

public import FiniteTopologyRiseTightShared
public import FiniteTopologyLSWeakDeletionHighTargetFourMiddleObstructions
public import FiniteTopologyLSWeakDeletionHighTargetLowerHexagon

@[expose] public section

namespace FiniteTopology.RiseTight
open Set Topology ContinuousMap ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {P : Type u} [PartialOrder P] [Finite P] {x : P}
variable {C : Type v} [PartialOrder C]

/-- A maximal common predecessor extending a given point. -/
theorem top_over [Finite C] {p i j : C} (pi : p ≤ i) (pj : p ≤ j) :
    ∃ q : C, p ≤ q ∧ q ≤ i ∧ q ≤ j ∧ ∀ s : C, q ≤ s → s ≤ i → s ≤ j → s ≤ q := by
  obtain ⟨q, hq⟩ := (Set.toFinite {s : C | p ≤ s ∧ s ≤ i ∧ s ≤ j}).exists_maximal
    ⟨p,le_rfl,pi,pj⟩
  obtain ⟨pq,qi,qj⟩ := hq.prop
  exact ⟨q,pq,qi,qj,fun _ qs si sj => hq.le_of_ge ⟨pq.trans qs,si,sj⟩ qs⟩

/-- Two incomparable shared middle predecessors which both lie immediately below the
same tip must have a meet whenever that pair of tips lies in a chart. -/
theorem two_meet [Fintype C] (d : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (few : (middle C).card ≤ 3)
    {a b i j : C} (am : IsMax a) (ab : a ≠ b)
    (im : IsMiddle i) (jm : IsMiddle j) (nij : ¬ i ≤ j) (nji : ¬ j ≤ i)
    (ia : i < a) (ib : i < b) (ja : j < a) (jb : j < b)
    (side : ∀ {z : C}, IsMiddle z → z < a → z ≤ i ∨ z ≤ j)
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (d.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (d.toSource b) ∈ U) (cat : IsCategoricalOpen U) :
    ∃ p : C, p ≤ i ∧ p ≤ j ∧ ∀ r : C, r ≤ i → r ≤ j → r ≤ p := by
  have ij : i ≠ j := fun e => nij e.le
  have nonempty : ∃ p : C, p ≤ i ∧ p ≤ j := by
    by_contra separated
    have cut {z t : C} (zt : z < t) (ta : t < a) : z ≤ i ↔ t ≤ i := by
      refine ⟨fun zi => ?_,fun ti => zt.le.trans ti⟩
      exact (side ⟨fun h => h.not_lt zt,fun h => h.not_lt ta⟩ ta).resolve_right
        fun tj => separated ⟨z,zi,zt.le.trans tj⟩
    exact d.not_categoricalOpen_rectangle_of_tip_cut weak am ab ia.le ib.le ja.le jb.le
      (· ≤ i) ia.not_ge cut le_rfl nji ha hb cat
  have freeI : i ⋖ a := by
    refine ⟨ia,fun {z} iz za => ?_⟩
    exact (side ⟨fun h => h.not_lt iz,fun h => h.not_lt za⟩ za).elim
      iz.not_ge fun zj => nij (iz.le.trans zj)
  have freeJ : j ⋖ a := by
    refine ⟨ja,fun {z} jz za => ?_⟩
    exact (side ⟨fun h => h.not_lt jz,fun h => h.not_lt za⟩ za).elim
      (fun zi => nji (jz.le.trans zi)) jz.not_ge
  have ruled {p q : C} (pq : p ≠ q) (pm : IsMin p)
      (pi : p < i) (pj : p < j) (qi : q < i) (qj : q < j)
      (top : ∀ s : C, p ≤ s → s ≤ i → s ≤ j → s ≤ p) : False := by
    by_cases free : p ⋖ i
    · exact d.not_categoricalOpen_free_triangle_octahedron weak pq ij ab pm am free freeI
        pi pj qi qj ia ib ja jb ha hb cat
    have alt : p ⋖ j := by
      refine ⟨pj,fun {z} pz zj => ?_⟩
      have zm : IsMiddle z := ⟨fun h => h.not_lt pz,fun h => h.not_lt zj⟩
      have iz : i ≠ z := fun e => nij (e.le.trans zj.le)
      refine free ⟨pi,fun {w} pw wi => ?_⟩
      have wm : IsMiddle w := ⟨fun h => h.not_lt pw,fun h => h.not_lt wi⟩
      rcases one_of_three_middle few im jm zm ij iz zj.ne.symm wm with e|e|e
      · exact wi.ne e
      · exact nji (e.ge.trans wi.le)
      exact pw.not_ge (top w pw.le wi.le (e.le.trans zj.le))
    exact d.not_categoricalOpen_free_triangle_octahedron weak pq ij.symm ab pm am alt freeJ
      pj pi qj qi ja jb ia ib ha hb cat
  obtain ⟨s,si,sj⟩ := nonempty
  obtain ⟨p,_,pi,pj,top⟩ := top_over si sj
  refine ⟨p,pi,pj,fun r ri rj => ?_⟩
  obtain ⟨q,rq,qi,qj,top'⟩ := top_over ri rj
  by_cases pq : p = q
  · exact rq.trans pq.ge
  have pi' := lt_of_le_of_ne pi (fun e => nij (e.ge.trans pj))
  have pj' := lt_of_le_of_ne pj (fun e => nji (e.ge.trans pi))
  have qi' := lt_of_le_of_ne qi (fun e => nij (e.ge.trans qj))
  have qj' := lt_of_le_of_ne qj (fun e => nji (e.ge.trans qi))
  by_cases pm : IsMin p
  · exact (ruled pq pm pi' pj' qi' qj' top).elim
  by_cases qm : IsMin q
  · exact (ruled (Ne.symm pq) qm qi' qj' pi' pj' top').elim
  have midP : IsMiddle p := ⟨pm,fun h => h.not_lt pi'⟩
  have midQ : IsMiddle q := ⟨qm,fun h => h.not_lt qi'⟩
  rcases one_of_three_middle few im jm midP ij pi'.ne.symm pj'.ne.symm midQ with e|e|e
  · exact (qi'.ne e).elim
  · exact (qj'.ne e).elim
  exact (pq e.symm).elim

#print axioms top_over
#print axioms two_meet
end FiniteTopology.RiseTight
