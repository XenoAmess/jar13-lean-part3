module

public import FiniteTopologyR865DeepSixRepeatedMiddleLayout
public import FiniteTopologyLSDepthTwoExtremalCategories

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle

open Topology ObstructionStructure

set_option maxRecDepth 21000
set_option maxHeartbeats 1200000

/-- The three intermediate vertices have the same two strictly lower corners.
The remaining two minima are outside the support. -/
structure FourMinimumLayout (P : Type*) [PartialOrder P] where
  point : (Fin 4 ⊕ Fin 3 ⊕ Fin 6) ≃ P
  low_min : ∀ a : Fin 4, IsMin (point (.inl a))
  peak_max : ∀ a : Fin 6, IsMax (point (.inr (.inr a)))
  middle_not_max : ∀ a : Fin 3, ¬ IsMax (point (.inr (.inl a)))
  lower_middle : ∀ (a : Fin 3) (p : P),
    p < point (.inr (.inl a)) ↔ p=point (.inl 0) ∨ p=point (.inl 1)

namespace FourMinimumLayout

variable {P : Type*} [PartialOrder P]

def low (g : FourMinimumLayout P) (a : Fin 4) : P := g.point (.inl a)
def mid (g : FourMinimumLayout P) (a : Fin 3) : P := g.point (.inr (.inl a))
def peak (g : FourMinimumLayout P) (a : Fin 6) : P := g.point (.inr (.inr a))

theorem low_injective (g : FourMinimumLayout P) : Function.Injective g.low :=
  fun _ _ eq => Sum.inl.inj (g.point.injective eq)

theorem peak_injective (g : FourMinimumLayout P) : Function.Injective g.peak :=
  fun _ _ eq => Sum.inr.inj (Sum.inr.inj (g.point.injective eq))

theorem mid_ne_low (g : FourMinimumLayout P) (a : Fin 3) (b : Fin 4) : g.mid a ≠ g.low b :=
  fun eq => Sum.inr_ne_inl (g.point.injective eq)

theorem peak_ne_low (g : FourMinimumLayout P) (a : Fin 6) (b : Fin 4) : g.peak a ≠ g.low b :=
  fun eq => Sum.inr_ne_inl (g.point.injective eq)

theorem peak_ne_mid (g : FourMinimumLayout P) (a : Fin 6) (b : Fin 3) : g.peak a ≠ g.mid b :=
  fun eq => Sum.inr_ne_inl (Sum.inr.inj (g.point.injective eq))

theorem roles (g : FourMinimumLayout P) (p : P) :
    (∃ a : Fin 4, p=g.low a) ∨ (∃ a : Fin 3, p=g.mid a) ∨ (∃ a : Fin 6, p=g.peak a) := by
  cases h : g.point.symm p with
  | inl a => exact Or.inl ⟨a,(g.point.apply_symm_apply p).symm.trans (congrArg g.point h)⟩
  | inr upper =>
    cases upper with
    | inl a => exact Or.inr (Or.inl ⟨a,(g.point.apply_symm_apply p).symm.trans (congrArg g.point h)⟩)
    | inr a => exact Or.inr (Or.inr ⟨a,(g.point.apply_symm_apply p).symm.trans (congrArg g.point h)⟩)

theorem below_mid (g : FourMinimumLayout P) (a : Fin 3) (p : P) :
    p < g.mid a ↔ p=g.low 0 ∨ p=g.low 1 :=
  g.lower_middle a p

theorem above_mid_is_peak (g : FourMinimumLayout P) {p : P} {a : Fin 3} (gt : g.mid a < p) :
    ∃ h, p=g.peak h := by
  rcases g.roles p with ⟨a,rfl⟩ | ⟨b,rfl⟩ | upper
  · exact (gt.not_ge (g.low_min a gt.le)).elim
  · exact (((g.below_mid b _).mp gt).elim (g.mid_ne_low a 0) (g.mid_ne_low a 1)).elim
  · exact upper

abbrev Deleted (g : FourMinimumLayout P) (i : Fin 4) := {p : P // p≠g.low i}
abbrev Extremal (g : FourMinimumLayout P) (i : Fin 4) :=
  {p : {p : P // p≠g.low i} // ∀ a : Fin 3, p.val≠g.mid a}

theorem surviving_lower_corner_below_middle (g : FourMinimumLayout P) {i j : Fin 4}
    (different : i≠j) (cornerI : i=0 ∨ i=1) (cornerJ : j=0 ∨ j=1)
    {a : Fin 3} {p : g.Deleted i} (less : p.val < g.mid a) : p.val=g.low j := by
  have both := (g.below_mid a _).mp less
  rcases cornerI with rfl | rfl <;> rcases cornerJ with rfl | rfl
  · exact (different rfl).elim
  · exact both.resolve_left p.property
  · exact both.resolve_right p.property
  · exact (different rfl).elim

theorem ordinary_extremal_retract (g : FourMinimumLayout P) {i j : Fin 4}
    (different : i≠j) (cornerI : i=0 ∨ i=1) (cornerJ : j=0 ∨ j=1)
    {b : Nat} (cover : HasCategoricalOpenCover (WithLowerSet (g.Deleted i)) b) :
    HasCategoricalOpenCover (WithLowerSet (g.Extremal i)) b := by
  classical
  let keep : g.Extremal i →o g.Deleted i := ⟨Subtype.val,fun _ _ h => h⟩
  let other : g.Extremal i :=
    ⟨⟨g.low j,fun eq => different (g.low_injective eq).symm⟩,fun a eq => g.mid_ne_low a j eq.symm⟩
  let f (p : g.Deleted i) : g.Extremal i :=
    if h : ∃ a : Fin 3, p.val=g.mid a then other else ⟨p,fun a eq => h ⟨a,eq⟩⟩
  have folds (p : g.Deleted i) (h : ∃ a : Fin 3, p.val=g.mid a) : f p=other := by
    unfold f
    exact dif_pos h
  have keeps (p : g.Deleted i) (h : ¬ ∃ a : Fin 3, p.val=g.mid a) :
      f p = ⟨p,fun a eq => h ⟨a,eq⟩⟩ := by
    unfold f
    exact dif_neg h
  have compare (p : g.Deleted i) : (f p).val ≤ p := by
    by_cases hm : ∃ a : Fin 3, p.val=g.mid a
    · rw [folds p hm]
      obtain ⟨a,eq⟩ := hm
      change g.low j ≤ p.val
      rw [eq]
      exact ((g.below_mid a _).mpr (cornerJ.elim (fun h => Or.inl (congrArg g.low h))
        (fun h => Or.inr (congrArg g.low h)))).le
    · rw [keeps p hm]
  let fold : g.Deleted i →o g.Extremal i :=
    ⟨f,by
      intro p q le
      by_cases hm : ∃ a : Fin 3, q.val=g.mid a
      · obtain ⟨a,eq⟩ := hm
        have sameQ : f q=other := folds q ⟨a,eq⟩
        rcases lt_or_eq_of_le le with lt | rfl
        · have pLow := g.surviving_lower_corner_below_middle different cornerI cornerJ
            (p := p) (a := a) (eq ▸ lt)
          have hp : ¬ ∃ a : Fin 3, p.val=g.mid a := fun ⟨k,hit⟩ =>
            g.mid_ne_low k j (hit.symm.trans pLow)
          rw [sameQ,keeps p hp]
          exact pLow.le
        · exact le_rfl
      · change (f p).val ≤ (f q).val
        rw [keeps q hm]
        exact (compare p).trans le⟩
  have fixed (p : g.Extremal i) : fold (keep p)=p := by
    have noMid : ¬ ∃ a : Fin 3, p.val.val=g.mid a := fun ⟨a,h⟩ => p.property a h
    apply Subtype.ext
    change (f p.val).val = p.val
    rw [keeps p.val noMid]
  exact cover.of_retraction (WithLowerSet.map keep) (WithLowerSet.map fold) (by
    ext p
    exact WithLowerSet.ofLowerSet.injective (fixed p.ofLowerSet))

#print axioms ordinary_extremal_retract

end FourMinimumLayout
end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle