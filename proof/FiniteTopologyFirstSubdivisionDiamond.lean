module

public import FiniteTopologyFirstSubdivisionLeaves

@[expose] public section

namespace FiniteTopology.ChainIntervals.First
open Set Topology SimpleGraph ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {C : Type v} [PartialOrder C]


def Crosses (p a : C) : Prop :=
  ∀ ⦃s t u⦄, s ≤ p → a ≤ u → s ≤ t → t ≤ u → t ≤ p ∨ a ≤ t

theorem local_detector {p a : C} (pa : p ⋖ a) (localCut : Crosses p a) :
    ∃ c : BinaryOneCocycle C, ∀ {s t : C}, s ⋖ t →
      c.weight s t = freeEdgeWeight p a s t := by
  classical
  let w (s t : C) : ZMod 2 := if s ≤ p ∧ a ≤ t then 1 else 0
  refine ⟨⟨w, ?_⟩, ?_⟩
  · intro s t u st tu
    by_cases h : s ≤ p ∧ a ≤ u
    · rcases localCut h.1 h.2 st tu with tp | at'
      · have no : ¬ a ≤ t := fun at' => pa.lt.not_ge (at'.trans tp)
        simp [w, h.1, h.2, tp, no]
      · have no : ¬ t ≤ p := fun tp => pa.lt.not_ge (at'.trans tp)
        simp [w, h.1, h.2, no, at']
    · have l : ¬ (s ≤ p ∧ a ≤ t) := fun e => h ⟨e.1, e.2.trans tu⟩
      have r : ¬ (t ≤ p ∧ a ≤ u) := fun e => h ⟨st.trans e.1, e.2⟩
      simp only [w, ite_eq_right h, ite_eq_right l, ite_eq_right r, zero_add]
  · intro s t st
    have equiv : (s ≤ p ∧ a ≤ t) ↔ s = p ∧ t = a := by
      constructor
      · rintro ⟨sp, at'⟩
        exact ⟨sp.eq_of_not_lt (fun lt => st.2 lt (pa.lt.trans_le at')),
          (at'.eq_of_not_lt (fun lt => st.2 (sp.trans_lt pa.lt) lt)).symm⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨le_rfl, le_rfl⟩
    simp only [w, freeEdgeWeight, equiv]


theorem unique_bridge {A : Set (BarycentricSubdivision C)}
    (pot : Potentials A) {p a : C} (pa : p ⋖ a) (used : Used A p a)
    (cut : Crosses p a) : Separates (StepEdge A) p a := by
  obtain ⟨c,w⟩ := local_detector pa cut
  obtain ⟨f,h⟩ := pot c
  have zz (z : ZMod 2) : z + z = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have ne : f a ≠ f p := by
    intro eq
    have j := (w pa).symm.trans (h pa.lt.le used)
    rw [eq,zz] at j
    simp [freeEdgeWeight] at j
  have identify {x y : C} (xy : x ⋖ y) (use : Used A x y) (neq : f x ≠ f y) :
      x = p ∧ y = a := by
    by_contra no
    have j := (w xy).symm.trans (h xy.lt.le use)
    simp only [freeEdgeWeight, ite_eq_right no] at j
    have k := congrArg (fun z : ZMod 2 => z + f y) j
    exact neq (by simpa only [zero_add,add_assoc,zz,add_zero] using k.symm)
  refine ⟨fun z => f z = f p, rfl, ne, ?_⟩
  intro u v uv hu hv
  have neq : f u ≠ f v := fun e => hv (e.symm.trans hu)
  rcases uv.2 with up | down
  · exact identify up uv.1 neq
  · obtain ⟨e,_⟩ := identify down (reverse_step uv).1 neq.symm
    exact (hv (congrArg f e)).elim

/-- The full three-level suborder on the common strict bounds and
the distinguished middle pair. -/
def Common (r s x : C) : Prop :=
  x = r ∨ x = s ∨ (x < r ∧ x < s) ∨ (r < x ∧ s < x)

def Middles (r s : C) : Prop :=
  ∀ ⦃a x b : C⦄, a < x → x < b → x = r ∨ x = s

theorem endpoints_common {r s p a : C} (mid : Middles r s) (pa : p ⋖ a)
    (fail : ¬ Crosses p a) :
    Common r s p ∧ Common r s a ∧ (p = r ∨ a = r ∨ p = s ∨ a = s) := by
  unfold Crosses at fail
  push Not at fail
  obtain ⟨l,t,u,lp,au,lt',tu,ntp,nat⟩ := fail
  have low := lt_of_le_not_ge lt' (fun e => ntp (e.trans lp))
  have high := lt_of_le_not_ge tu (fun e => nat (au.trans e))
  have tm := mid low high
  have tp : t ≠ p := fun e => ntp e.le
  have ta : t ≠ a := fun e => nat e.ge
  rcases lp.eq_or_lt with e | pl
  · subst l
    have at' := lt_of_le_not_ge au (fun e => pa.2 low (lt_of_le_of_ne (tu.trans e) ta))
    have am := mid pa.lt at'
    have strictCover := pa.lt
    unfold Common
    rcases am with rfl | rfl <;> rcases tm with h | h <;> subst t <;> grind
  · have pm := mid pl pa.lt
    have eq : a = u := by
      apply au.eq_of_not_lt
      intro strict
      have am := mid pa.lt strict
      have diff := pa.lt.ne
      grind
    subst u
    have strictCover := pa.lt
    unfold Common
    rcases pm with rfl | rfl <;> rcases tm with h | h <;> subst t <;> grind

theorem leaf_free_common {r s : C} (mid : Middles r s)
    {A : Set (BarycentricSubdivision C)} (pot : Potentials A)
    {T : Finset C} (rich : NoLeaf (StepEdge A) T) :
    ∀ x ∈ T, Common r s x := by
  have outside : ∀ a b, StepEdge A a b → a ≠ r → b ≠ r → a ≠ s → b ≠ s →
      Separates (StepEdge A) a b := by
    intro a b h ar br as' bs
    rcases h.2 with up | down
    · refine unique_bridge pot up h.1 (Classical.byContradiction fun no => ?_)
      exact (endpoints_common mid up no).2.2.elim ar
        (fun h => h.elim br (fun h => h.elim as' bs))
    · refine separates_symm reverse_step
        (unique_bridge pot down (reverse_step h).1 (Classical.byContradiction fun no => ?_))
      exact (endpoints_common mid down no).2.2.elim br
        (fun h => h.elim ar (fun h => h.elim bs as'))
  intro x hx
  obtain ⟨y,hy,xy,_⟩ := rich x hx x
  have no := no_cut_two reverse_step step_ne rich r s outside hx hy
  rcases xy.2 with up | down
  · exact (endpoints_common mid up (fun h => no (unique_bridge pot up xy.1 h))).1
  · exact (endpoints_common mid down (fun h => no (separates_symm reverse_step
      (unique_bridge pot down (reverse_step xy).1 h)))).2.1

#print axioms local_detector
#print axioms unique_bridge
#print axioms endpoints_common
#print axioms leaf_free_common
end FiniteTopology.ChainIntervals.First
