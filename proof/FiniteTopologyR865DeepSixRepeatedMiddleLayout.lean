module

public import FiniteTopologyR865DeepSixRepeatedMiddleSquareObstruction
import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle

open Topology ContinuousMap ObstructionStructure

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

structure Layout (P : Type*) [PartialOrder P] (t k : Nat) where
  point : (Fin 3 ⊕ Fin t ⊕ Fin k) ≃ P
  someMid : Fin t
  low_isMin : ∀ i : Fin 3, IsMin (point (.inl i))
  peak_isMax : ∀ i : Fin k, IsMax (point (.inr (.inr i)))
  mid_notMax : ∀ i : Fin t, ¬ IsMax (point (.inr (.inl i)))
  below_mid : ∀ (i : Fin t) (p : P),
    p < point (.inr (.inl i)) ↔ p = point (.inl 0) ∨ p = point (.inl 1)

namespace Layout

variable {P : Type*} [PartialOrder P] {t peaks : Nat}

def low (g : Layout P t peaks) (i : Fin 3) : P := g.point (.inl i)
def mid (g : Layout P t peaks) (i : Fin t) : P := g.point (.inr (.inl i))
def peak (g : Layout P t peaks) (i : Fin peaks) : P := g.point (.inr (.inr i))

theorem low_injective (g : Layout P t peaks) : Function.Injective g.low := by
  intro i j same
  exact Sum.inl.inj (g.point.injective same)

theorem mid_injective (g : Layout P t peaks) : Function.Injective g.mid := by
  intro i j same
  exact Sum.inl.inj (Sum.inr.inj (g.point.injective same))

theorem peak_injective (g : Layout P t peaks) : Function.Injective g.peak := by
  intro i j same
  exact Sum.inr.inj (Sum.inr.inj (g.point.injective same))

theorem mid_ne_low (g : Layout P t peaks) (i : Fin t) (j : Fin 3) : g.mid i ≠ g.low j :=
  fun h => Sum.inr_ne_inl (g.point.injective h)

theorem mid_ne_peak (g : Layout P t peaks) (i : Fin t) (j : Fin peaks) : g.mid i ≠ g.peak j :=
  fun h => Sum.inl_ne_inr (Sum.inr.inj (g.point.injective h))

theorem roles (g : Layout P t peaks) (p : P) :
    (∃ i, p = g.low i) ∨ (∃ i, p = g.mid i) ∨ (∃ i, p = g.peak i) := by
  obtain ⟨i, rfl⟩ := g.point.surjective p
  rcases i with i | i
  · exact Or.inl ⟨i, rfl⟩
  · rcases i with i | i
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, rfl⟩)

theorem corner_below_mid (g : Layout P t peaks) {i : Fin 3} (corner : i = 0 ∨ i = 1) (j : Fin t) :
    g.low i < g.mid j := by
  apply (g.below_mid j _).mpr
  exact corner.imp (congrArg g.low) (congrArg g.low)

theorem above_mid_is_peak (g : Layout P t peaks) {i : Fin t} {p : P}
    (above : g.mid i < p) : ∃ j, p = g.peak j := by
  rcases g.roles p with ⟨j, rfl⟩ | ⟨j, rfl⟩ | hit
  · exact (above.not_ge (g.low_isMin j above.le)).elim
  · rcases (g.below_mid j _).mp above with left | right
    · exact (g.mid_ne_low i 0 left).elim
    · exact (g.mid_ne_low i 1 right).elim
  · exact hit

abbrev UpperOfCorner (g : Layout P t peaks) (i : Fin 3) := {p : P // g.low i < p}

theorem above_corner_not_low (g : Layout P t peaks) {i j : Fin 3} {p : P}
    (strict : g.low i < p) : p ≠ g.low j := by
  rintro rfl
  exact strict.not_ge (g.low_isMin j strict.le)

theorem above_corner_is_mid_or_peak (g : Layout P t peaks) {i : Fin 3} {p : P}
    (above : g.low i < p) : (∃ j, p = g.mid j) ∨ ∃ j, p = g.peak j := by
  rcases g.roles p with ⟨j, low⟩ | other
  · exact (g.above_corner_not_low above low).elim
  · exact other

theorem upper_of_corner_height_one (g : Layout P t peaks) (i : Fin 3)
    {u v : g.UpperOfCorner i} (lt : u < v) : IsMin u ∧ ¬ IsMin v := by
  have un : ∃ k : Fin t, u.val = g.mid k := by
    rcases g.above_corner_is_mid_or_peak u.property with hit | ⟨j, peak⟩
    · exact hit
    · have uMax : IsMax u.val := peak.symm ▸ g.peak_isMax j
      exact (lt.not_ge (uMax lt.le)).elim
  obtain ⟨k, mid⟩ := un
  refine ⟨?_, fun minimal => lt.not_ge (minimal lt.le)⟩
  intro w wu
  rcases lt_or_eq_of_le wu with strictly | eq
  · have strict : w.val < g.mid k := by
      rw [← mid]
      exact strictly
    rcases (g.below_mid k _).mp strict with l | r
    · exact (g.above_corner_not_low w.property l).elim
    · exact (g.above_corner_not_low w.property r).elim
  · exact eq.ge

theorem corner_peak_attaches (g : Layout P t peaks) {i : Fin 3} (corner : i=0 ∨ i=1)
    (contractible : ContractibleSpace (WithUpperSet (g.UpperOfCorner i)))
    {j : Fin peaks} (above : g.low i < g.peak j) : ∃ k, g.mid k < g.peak j := by
  by_contra! none
  let v : g.UpperOfCorner i := ⟨g.peak j,above⟩
  have isolated (y : g.UpperOfCorner i) (edge : y ≤ v ∨ v ≤ y) : y = v := by
    apply Subtype.ext
    rcases edge with below | aboveV
    · change y.val ≤ g.peak j at below
      rcases lt_or_eq_of_le below with ys | eq
      · rcases g.above_corner_is_mid_or_peak y.property with ⟨k,mid⟩ | ⟨k,peak⟩
        · rw [mid] at ys
          exact (none k ys).elim
        · rw [peak] at ys
          exact (ys.not_ge (g.peak_isMax k ys.le)).elim
      · exact eq
    · change g.peak j ≤ y.val at aboveV
      exact le_antisymm (g.peak_isMax j aboveV) aboveV
  let w : g.UpperOfCorner i := ⟨g.mid g.someMid,g.corner_below_mid corner g.someMid⟩
  have same := eq_of_isolated_in_contractible_upper contractible v isolated w
  exact g.mid_ne_peak g.someMid j (congrArg Subtype.val same)

theorem shared_middle_unique (g : Layout P t peaks) {i : Fin 3} (corner : i=0 ∨ i=1)
    (contractible : ContractibleSpace (WithUpperSet (g.UpperOfCorner i)))
    {a b : Fin peaks} (ab : a ≠ b) {u v : Fin t}
    (ua : g.mid u < g.peak a) (ub : g.mid u < g.peak b)
    (va : g.mid v < g.peak a) (vb : g.mid v < g.peak b) : u = v := by
  by_contra different
  let left : g.UpperOfCorner i := ⟨g.mid u,g.corner_below_mid corner u⟩
  let right : g.UpperOfCorner i := ⟨g.mid v,g.corner_below_mid corner v⟩
  let tipA : g.UpperOfCorner i := ⟨g.peak a,(g.corner_below_mid corner u).trans ua⟩
  let tipB : g.UpperOfCorner i := ⟨g.peak b,(g.corner_below_mid corner u).trans ub⟩
  have neLeft : left ≠ right := fun same => different (g.mid_injective (congrArg Subtype.val same))
  have neTips : tipA ≠ tipB := fun same => ab (g.peak_injective (congrArg Subtype.val same))
  exact no_contractible_square_of_height_one (fun h => g.upper_of_corner_height_one i h)
    neLeft neTips (show left < tipA from ua) (show left < tipB from ub)
    (show right < tipA from va) (show right < tipB from vb) contractible

theorem common_contractible_of_shared_mid_without_outside (g : Layout P t peaks)
    {i : Fin 3} (corner : i=0 ∨ i=1)
    (contractible : ContractibleSpace (WithUpperSet (g.UpperOfCorner i)))
    {a b : Fin peaks} (ab : a ≠ b) {j : Fin t}
    (edge : g.mid j < g.peak a) (other : g.mid j < g.peak b)
    (apart : ¬ g.low 2 ≤ g.peak a) :
    ContractibleSpace (WithLowerSet {p : P // p ≤ g.peak a ∧ p ≤ g.peak b}) := by
  let D := {p : P // p ≤ g.peak a ∧ p ≤ g.peak b}
  let center : D := ⟨g.mid j,edge.le,other.le⟩
  have peaksDistinct : g.peak a ≠ g.peak b := fun eq => ab (g.peak_injective eq)
  have greatest (w : D) : w ≤ center := by
    change w.val ≤ g.mid j
    rcases g.roles w.val with ⟨k, low⟩ | ⟨k, mid⟩ | ⟨k, peak⟩
    · rw [low]
      fin_cases k
      · exact ((g.below_mid j _).mpr (Or.inl rfl)).le
      · exact ((g.below_mid j _).mpr (Or.inr rfl)).le
      · exact (apart (low ▸ w.property.1)).elim
    · have toA : g.mid k < g.peak a := lt_of_le_of_ne (mid ▸ w.property.1) (g.mid_ne_peak k a)
      have toB : g.mid k < g.peak b := lt_of_le_of_ne (mid ▸ w.property.2) (g.mid_ne_peak k b)
      have same := g.shared_middle_unique corner contractible ab toA toB edge other
      simpa only [mid, same] using (le_rfl : g.mid j ≤ g.mid j)
    · have aboveA : g.peak k ≤ g.peak a := peak ▸ w.property.1
      have aboveB : g.peak k ≤ g.peak b := peak ▸ w.property.2
      have eA : g.peak k = g.peak a := le_antisymm aboveA (g.peak_isMax k aboveA)
      have eB : g.peak k = g.peak b := le_antisymm aboveB (g.peak_isMax k aboveB)
      exact (peaksDistinct (eA.symm.trans eB)).elim
  change ContractibleSpace (WithLowerSet D)
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨WithLowerSet.toLowerSet center, ?_⟩
  have const_map : WithLowerSet.map (OrderHom.const D center) =
      ContinuousMap.const (WithLowerSet D) (WithLowerSet.toLowerSet center) := by
    ext x
    rfl
  rw [← const_map]
  simpa only [WithLowerSet.map_id] using
    lowerSet_homotopic_of_pointwise_le (OrderHom.id : D →o D) (OrderHom.const D center) greatest

#print axioms corner_peak_attaches
#print axioms shared_middle_unique
#print axioms common_contractible_of_shared_mid_without_outside

end Layout
end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle
