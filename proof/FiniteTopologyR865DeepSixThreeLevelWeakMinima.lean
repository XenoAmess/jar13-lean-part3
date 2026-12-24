module

public import FiniteTopologyR865DeepSixRepeatedMiddleSquareObstruction
public import FiniteTopologyR865DeepSixOriginalMaximaAboveBound

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold

open Topology ObstructionStructure RepeatedMiddle

/-- The middle vertices of a three-level order are incomparable. -/
structure ThreeLevelOrder (P : Type*) [PartialOrder P] (nLow nMid nHigh : Nat) where
  labels : Fin nLow ⊕ Fin nMid ⊕ Fin nHigh ≃ P
  low_minimal : ∀ i, IsMin (labels (.inl i))
  high_maximal : ∀ a, IsMax (labels (.inr (.inr a)))
  below_middle : ∀ i p, p < labels (.inr (.inl i)) → ∃ j, p = labels (.inl j)

namespace ThreeLevelOrder

variable {P : Type*} [PartialOrder P] {nLow nMid nHigh : Nat}

abbrev low (g : ThreeLevelOrder P nLow nMid nHigh) (i : Fin nLow) := g.labels (.inl i)
abbrev mid (g : ThreeLevelOrder P nLow nMid nHigh) (i : Fin nMid) := g.labels (.inr (.inl i))
abbrev peak (g : ThreeLevelOrder P nLow nMid nHigh) (a : Fin nHigh) := g.labels (.inr (.inr a))
abbrev Link (g : ThreeLevelOrder P nLow nMid nHigh) (i : Fin nLow) := {q : P // g.low i < q}

theorem in_levels (g : ThreeLevelOrder P nLow nMid nHigh) (q : P) :
    (∃ i, q=g.low i) ∨ (∃ i, q=g.mid i) ∨ ∃ a, q=g.peak a := by
  obtain ⟨i,rfl⟩ := g.labels.surjective q
  rcases i with i | (i | a)
  · exact Or.inl ⟨i,rfl⟩
  · exact Or.inr (Or.inl ⟨i,rfl⟩)
  · exact Or.inr (Or.inr ⟨a,rfl⟩)

theorem above_middle (g : ThreeLevelOrder P nLow nMid nHigh) {i : Fin nMid} {q : P}
    (strict : g.mid i < q) : ∃ a, q=g.peak a := by
  rcases g.in_levels q with ⟨j,eq⟩ | ⟨j,eq⟩ | peakCase
  · have minimal : IsMin q := eq.symm ▸ g.low_minimal j
    exact (strict.not_ge (minimal strict.le)).elim
  · have edge : g.mid i < g.mid j := by simpa only [eq] using strict
    obtain ⟨k,impossible⟩ := g.below_middle j (g.mid i) edge
    exact (Sum.inr_ne_inl (g.labels.injective impossible)).elim
  · exact peakCase

theorem above_minimum (g : ThreeLevelOrder P nLow nMid nHigh) {i : Fin nLow}
    {q : P} (strict : g.low i < q) : (∃ j, q=g.mid j) ∨ ∃ a, q=g.peak a := by
  rcases g.in_levels q with ⟨j,eq⟩ | other
  · have minimal : IsMin q := eq.symm ▸ g.low_minimal j
    exact (strict.not_ge (minimal strict.le)).elim
  · exact other

theorem upper_link_height (g : ThreeLevelOrder P nLow nMid nHigh) {i : Fin nLow}
    {q p : g.Link i} (strict : q<p) : IsMin q ∧ ¬ IsMin p := by
  refine ⟨?_,fun min => strict.not_ge (min strict.le)⟩
  rcases g.above_minimum q.property with ⟨j,eq⟩ | ⟨a,eq⟩
  · intro w le
    rcases lt_or_eq_of_le le with below | same
    · have actual : w.val < g.mid j := eq ▸ below
      obtain ⟨k,member⟩ := g.below_middle j w.val actual
      have minimal : IsMin w.val := member.symm ▸ g.low_minimal k
      exact (w.property.not_ge (minimal w.property.le)).elim
    · exact same.ge
  · have maximal : IsMax q.val := eq.symm ▸ g.high_maximal a
    exact (strict.not_ge (maximal strict.le)).elim

theorem no_weak_middle (g : ThreeLevelOrder P nLow nMid nHigh) (clean : NoBeat P) (i : Fin nMid) :
    ¬ IsWeakPoint (g.mid i) := by
  rintro (low | high)
  · apply (clean (g.mid i)).2
    apply downBeat_of_contractible_antichain_link _ _ low
    intro a b le
    obtain ⟨j,eq⟩ := g.below_middle i b.val b.property
    have minimal : IsMin b.val := eq.symm ▸ g.low_minimal j
    have order : a.val≤b.val := le
    exact Subtype.ext (order.antisymm (minimal order))
  · apply (clean (g.mid i)).1
    apply upBeat_of_contractible_antichain_link _ _ high
    intro a b le
    obtain ⟨j,eq⟩ := g.above_middle a.property
    have maximal : IsMax a.val := eq.symm ▸ g.high_maximal j
    have order : a.val≤b.val := le
    exact Subtype.ext (order.antisymm (maximal order))

theorem upper_link_of_weak_minimum (g : ThreeLevelOrder P nLow nMid nHigh) (i : Fin nLow)
    (weak : IsWeakPoint (g.low i)) : ContractibleSpace (WithUpperSet (g.Link i)) := by
  rcases weak with below | above
  · obtain ⟨z,_⟩ := (contractible_iff_id_nullhomotopic _).mp below
    have strict := z.ofUpperSet.property
    exact (strict.not_ge (g.low_minimal i strict.le)).elim
  · exact above

theorem no_weak_minimum_without_middle (g : ThreeLevelOrder P nLow nMid nHigh) (clean : NoBeat P)
    (i : Fin nLow) (none : ∀ j, ¬g.low i < g.mid j) : ¬ IsWeakPoint (g.low i) := by
  intro weak
  apply (clean (g.low i)).1
  apply upBeat_of_contractible_antichain_link _ _ (g.upper_link_of_weak_minimum i weak)
  intro p q le
  rcases g.above_minimum p.property with ⟨j,eq⟩ | ⟨a,eq⟩
  · exact (none j (eq ▸ p.property)).elim
  · have max : IsMax p.val := eq.symm ▸ g.high_maximal a
    have order : p.val≤q.val := le
    exact Subtype.ext (order.antisymm (max order))

theorem no_weak_minimum_of_isolated_peak (g : ThreeLevelOrder P nLow nMid nHigh) {i : Fin nLow}
    {j : Fin nMid} {a : Fin nHigh} (middle : g.low i < g.mid j) (tip : g.low i < g.peak a)
    (disjoint : ∀ k, g.low i < g.mid k → ¬g.mid k < g.peak a) : ¬ IsWeakPoint (g.low i) := by
  intro weak
  let p : g.Link i := ⟨g.peak a,tip⟩
  let q : g.Link i := ⟨g.mid j,middle⟩
  have isolated (u : g.Link i) (related : u≤p ∨ p≤u) : u=p := by
    apply Subtype.ext
    rcases related with before | after
    · change u.val≤g.peak a at before
      rcases lt_or_eq_of_le before with strict | eq
      · rcases g.above_minimum u.property with ⟨k,eq⟩ | ⟨b,eq⟩
        · exact (disjoint k (eq ▸ u.property) (eq ▸ strict)).elim
        · have maximal : IsMax u.val := eq.symm ▸ g.high_maximal b
          exact (strict.not_ge (maximal strict.le)).elim
      · exact eq
    · exact (g.high_maximal a after).antisymm after
  have equal := eq_of_isolated_in_contractible_upper (g.upper_link_of_weak_minimum i weak) p isolated q
  have clash : g.mid j=g.peak a := congrArg Subtype.val equal
  exact Sum.inl_ne_inr (Sum.inr.inj (g.labels.injective clash))

theorem no_weak_minimum_of_square (g : ThreeLevelOrder P nLow nMid nHigh) {i : Fin nLow}
    {j k : Fin nMid} (midDistinct : j≠k) {a b : Fin nHigh} (peakDistinct : a≠b)
    (first : g.low i<g.mid j) (second : g.low i<g.mid k)
    (ja : g.mid j<g.peak a) (jb : g.mid j<g.peak b)
    (ka : g.mid k<g.peak a) (kb : g.mid k<g.peak b) : ¬ IsWeakPoint (g.low i) := by
  intro weak
  let p : g.Link i := ⟨g.mid j,first⟩
  let q : g.Link i := ⟨g.mid k,second⟩
  let u : g.Link i := ⟨g.peak a,first.trans ja⟩
  let v : g.Link i := ⟨g.peak b,first.trans jb⟩
  have differentMids : p≠q := fun eq => midDistinct
    (Sum.inl.inj (Sum.inr.inj (g.labels.injective (congrArg Subtype.val eq))))
  have differentTips : u≠v := fun eq => peakDistinct
    (Sum.inr.inj (Sum.inr.inj (g.labels.injective (congrArg Subtype.val eq))))
  exact no_contractible_square_of_height_one (fun edge => g.upper_link_height edge) differentMids differentTips
    (show p<u from ja) (show p<v from jb) (show q<u from ka) (show q<v from kb)
    (g.upper_link_of_weak_minimum i weak)

/-- When the geometric gates exclude all low vertices, a true weak deletion can only remove a peak. -/
theorem floor_of_rejected_minima (g : ThreeLevelOrder P nLow nMid nHigh) [Fintype P] (clean : NoBeat P)
    (reject : ∀ i, ¬ IsWeakPoint (g.low i))
    (mark : P) (weak : IsWeakPoint mark) {a b : Nat}
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasCategoricalOpenCover (WithLowerSet {q : P // q≠mark}) b) : a ≤ b+1 := by
  rcases g.in_levels mark with ⟨i,rfl⟩ | ⟨j,rfl⟩ | ⟨c,rfl⟩
  · exact (reject i weak).elim
  · exact (g.no_weak_middle clean j weak).elim
  · have bound := ordinary_le_add_maximaAbove_of_deletion (g.peak c) before after
    simpa only [maximaAbove_card_of_isMax (g.high_maximal c)] using bound

#print axioms no_weak_minimum_without_middle
#print axioms no_weak_minimum_of_isolated_peak
#print axioms no_weak_minimum_of_square
#print axioms floor_of_rejected_minima

end ThreeLevelOrder
end FiniteTopology.R865DeepSixThreshold