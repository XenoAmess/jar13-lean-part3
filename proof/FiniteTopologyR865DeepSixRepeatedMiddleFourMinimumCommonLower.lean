module

public import FiniteTopologyR865DeepSixRepeatedMiddleFourMinimumLayout
public import FiniteTopologyR865DeepSixRepeatedMiddleSquareObstruction

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.FourMinimumLayout

open Topology ObstructionStructure
set_option maxRecDepth 22000
set_option maxHeartbeats 1700000

variable {P : Type*} [PartialOrder P]

theorem mid_injective (g : FourMinimumLayout P) : Function.Injective g.mid :=
  fun _ _ eq => Sum.inl.inj (Sum.inr.inj (g.point.injective eq))

theorem corner_below_mid (g : FourMinimumLayout P) {i : Fin 4} (corner : i = 0 ∨ i = 1) (j : Fin 3) :
    g.low i < g.mid j := by
  apply (g.below_mid j _).mpr
  exact corner.imp (congrArg g.low) (congrArg g.low)

abbrev UpperOfCorner (g : FourMinimumLayout P) (i : Fin 4) := {p : P // g.low i < p}

theorem above_corner_not_low (g : FourMinimumLayout P) {i j : Fin 4} {p : P}
    (strict : g.low i < p) : p ≠ g.low j := by
  rintro rfl
  exact strict.not_ge (g.low_min j strict.le)

theorem above_corner_is_mid_or_peak (g : FourMinimumLayout P) {i : Fin 4} {p : P}
    (above : g.low i < p) : (∃ j, p = g.mid j) ∨ ∃ j, p = g.peak j := by
  rcases g.roles p with ⟨j, low⟩ | other
  · exact (g.above_corner_not_low above low).elim
  · exact other

theorem upper_of_corner_height_one (g : FourMinimumLayout P) (i : Fin 4)
    {u v : g.UpperOfCorner i} (lt : u < v) : IsMin u ∧ ¬ IsMin v := by
  have un : ∃ k : Fin 3, u.val = g.mid k := by
    rcases g.above_corner_is_mid_or_peak u.property with hit | ⟨j, peak⟩
    · exact hit
    · have uMax : IsMax u.val := peak.symm ▸ g.peak_max j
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

theorem corner_peak_attaches (g : FourMinimumLayout P) {i : Fin 4} (corner : i=0 ∨ i=1)
    (contractible : ContractibleSpace (WithUpperSet (g.UpperOfCorner i)))
    {j : Fin 6} (above : g.low i < g.peak j) : ∃ k, g.mid k < g.peak j := by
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
          exact (ys.not_ge (g.peak_max k ys.le)).elim
      · exact eq
    · change g.peak j ≤ y.val at aboveV
      exact le_antisymm (g.peak_max j aboveV) aboveV
  let w : g.UpperOfCorner i := ⟨g.mid (0 : Fin 3),g.corner_below_mid corner (0 : Fin 3)⟩
  have same := eq_of_isolated_in_contractible_upper contractible v isolated w
  exact g.peak_ne_mid j 0 (congrArg Subtype.val same.symm)

theorem shared_middle_unique (g : FourMinimumLayout P) {i : Fin 4} (corner : i=0 ∨ i=1)
    (contractible : ContractibleSpace (WithUpperSet (g.UpperOfCorner i)))
    {a b : Fin 6} (ab : a ≠ b) {u v : Fin 3}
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

theorem common_contractible_of_shared_mid_without_common_outside (g : FourMinimumLayout P)
    {i : Fin 4} (corner : i=0 ∨ i=1)
    (contractible : ContractibleSpace (WithUpperSet (g.UpperOfCorner i)))
    {a b : Fin 6} (ab : a ≠ b) {j : Fin 3}
    (edge : g.mid j < g.peak a) (other : g.mid j < g.peak b)
    (apart : ∀ i : Fin 4, i ≠ 0 → i ≠ 1 → ¬(g.low i ≤ g.peak a ∧ g.low i ≤ g.peak b)) :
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
      · exact (apart 2 (by decide) (by decide) ⟨low ▸ w.property.1, low ▸ w.property.2⟩).elim
      · exact (apart 3 (by decide) (by decide) ⟨low ▸ w.property.1, low ▸ w.property.2⟩).elim
    · have toA : g.mid k < g.peak a := lt_of_le_of_ne (mid ▸ w.property.1) (g.peak_ne_mid a k).symm
      have toB : g.mid k < g.peak b := lt_of_le_of_ne (mid ▸ w.property.2) (g.peak_ne_mid b k).symm
      have same := g.shared_middle_unique corner contractible ab toA toB edge other
      simpa only [mid, same] using (le_rfl : g.mid j ≤ g.mid j)
    · have aboveA : g.peak k ≤ g.peak a := peak ▸ w.property.1
      have aboveB : g.peak k ≤ g.peak b := peak ▸ w.property.2
      have eA : g.peak k = g.peak a := le_antisymm aboveA (g.peak_max k aboveA)
      have eB : g.peak k = g.peak b := le_antisymm aboveB (g.peak_max k aboveB)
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


#print axioms common_contractible_of_shared_mid_without_common_outside

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.FourMinimumLayout
