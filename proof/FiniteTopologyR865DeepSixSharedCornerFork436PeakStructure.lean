module

public import FiniteTopologyR865DeepSixSharedCornerFork436NoSquare
public import FiniteTopologyR865DeepSixSharedCornerFork436WeakLocations

import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.Fork436Layout

open Topology ObstructionStructure

set_option maxRecDepth 24000
set_option maxHeartbeats 2300000

variable {P : Type*} [PartialOrder P] [Fintype P]

theorem corner_peak_has_middle (g : Fork436Layout P) {i : Fin 4} (corner : i=0 ∨ i=1)
    (contractible : ContractibleSpace (WithUpperSet (g.UpperCorner i)))
    {a : Fin 6} (above : g.low i < g.peak a) : ∃ m, g.mid m < g.peak a := by
  by_contra! none
  let v : g.UpperCorner i := ⟨g.peak a,above⟩
  have isolated (p : g.UpperCorner i) (edge : p≤v ∨ v≤p) : p=v := by
    apply Subtype.ext
    rcases edge with le | le
    · change p.val ≤ g.peak a at le
      rcases lt_or_eq_of_le le with strict | eq
      · rcases g.above_corner_roles p.property with ⟨m,eqM⟩ | ⟨k,eqK⟩
        · exact (none m (eqM ▸ strict)).elim
        · have maximal : IsMax p.val := eqK.symm ▸ g.peak_max k
          exact (strict.not_ge (maximal strict.le)).elim
      · exact eq
    · change g.peak a ≤ p.val at le
      exact (g.peak_max a le).antisymm le
  let top : g.UpperCorner i := ⟨g.mid 2,g.corners_below_mid corner 2⟩
  have equal := eq_of_isolated_in_contractible_upper contractible v isolated top
  exact g.peak_ne_mid a 2 (congrArg Subtype.val equal.symm)

theorem all_mid_below_middle_top (g : Fork436Layout P) (i : Fin 3) : g.mid i ≤ g.mid 2 := by
  fin_cases i
  · exact (g.strict_mid_below_mid.mpr ⟨rfl,Or.inl rfl⟩).le
  · exact (g.strict_mid_below_mid.mpr ⟨rfl,Or.inr rfl⟩).le
  · exact le_rfl

theorem corner_peak_has_greatest_mid (g : Fork436Layout P) {i : Fin 4} (corner : i=0 ∨ i=1)
    (contractible : ContractibleSpace (WithUpperSet (g.UpperCorner i)))
    {a : Fin 6} (above : g.low i < g.peak a) :
    ∃ m, g.mid m < g.peak a ∧ ∀ j, g.mid j < g.peak a → g.mid j ≤ g.mid m := by
  by_cases top : g.mid 2 ≤ g.peak a
  · exact ⟨2,lt_of_le_of_ne top (g.peak_ne_mid a 2).symm,fun j _ => g.all_mid_below_middle_top j⟩
  · obtain ⟨m,lower⟩ := g.corner_peak_has_middle corner contractible above
    refine ⟨m,lower,?_⟩
    intro j also
    have nM : m≠2 := fun eq => top (eq ▸ lower.le)
    have nJ : j≠2 := fun eq => top (eq ▸ also.le)
    fin_cases m <;> fin_cases j
    · exact le_rfl
    · exact (top (g.peak_above_both_fork_feet_has_top_middle corner contractible a lower also)).elim
    · exact (nJ rfl).elim
    · exact (top (g.peak_above_both_fork_feet_has_top_middle corner contractible a also lower)).elim
    · exact le_rfl
    · exact (nJ rfl).elim
    · exact (nM rfl).elim
    · exact (nM rfl).elim
    · exact (nM rfl).elim

theorem corner_peak_has_outside_neighbour (g : Fork436Layout P) (clean : NoBeat P)
    {i : Fin 4} (corner : i=0 ∨ i=1)
    (contractible : ContractibleSpace (WithUpperSet (g.UpperCorner i)))
    {a : Fin 6} (above : g.low i < g.peak a) :
    g.low 2 ≤ g.peak a ∨ g.low 3 ≤ g.peak a := by
  by_contra! absent
  obtain ⟨m,strict,biggest⟩ := g.corner_peak_has_greatest_mid corner contractible above
  apply (clean (g.peak a)).2
  refine ⟨g.mid m,strict,?_⟩
  intro q qlt
  rcases g.roles q with ⟨k,rfl⟩ | ⟨j,rfl⟩ | ⟨b,rfl⟩
  · fin_cases k
    · exact (g.corners_below_mid (Or.inl rfl) m).le
    · exact (g.corners_below_mid (Or.inr rfl) m).le
    · exact (absent.1 qlt.le).elim
    · exact (absent.2 qlt.le).elim
  · exact biggest j qlt
  · exact (qlt.not_ge (g.peak_max b qlt.le)).elim

theorem shared_top_middle_peak_has_common_outside (g : Fork436Layout P)
    {i : Fin 4} (corner : i=0 ∨ i=1)
    (contractible : ContractibleSpace (WithUpperSet (g.UpperCorner i)))
    (peaks : (maxima P).card = 6) (before : HasOrdinaryCategory (WithLowerSet P) 6)
    {a b : Fin 6} (aTop : g.mid 2 < g.peak a) (bMarked : g.low i < g.peak b)
    (different : a≠b) :
    (g.low 2 ≤ g.peak a ∧ g.low 2 ≤ g.peak b) ∨
      (g.low 3 ≤ g.peak a ∧ g.low 3 ≤ g.peak b) := by
  by_contra! absent
  obtain ⟨m,belowB,allB⟩ := g.corner_peak_has_greatest_mid corner contractible bMarked
  have belowA : g.mid m < g.peak a := (g.all_mid_below_middle_top m).trans_lt aTop
  let Q := {p : P // p≤g.peak a ∧ p≤g.peak b}
  let center : Q := ⟨g.mid m,belowA.le,belowB.le⟩
  have all (p : Q) : p ≤ center := by
    change p.val ≤ g.mid m
    rcases g.roles p.val with ⟨k,eq⟩ | ⟨j,eq⟩ | ⟨c,eq⟩
    · rw [eq]
      fin_cases k
      · exact (g.corners_below_mid (Or.inl rfl) m).le
      · exact (g.corners_below_mid (Or.inr rfl) m).le
      · exact (absent.1 (eq ▸ p.property.1) (eq ▸ p.property.2)).elim
      · exact (absent.2 (eq ▸ p.property.1) (eq ▸ p.property.2)).elim
    · rw [eq]
      exact allB j (lt_of_le_of_ne (eq ▸ p.property.2) (g.peak_ne_mid b j).symm)
    · have pa : g.peak c ≤ g.peak a := eq ▸ p.property.1
      have pb : g.peak c ≤ g.peak b := eq ▸ p.property.2
      have ha := le_antisymm pa (g.peak_max c pa)
      have hb := le_antisymm pb (g.peak_max c pb)
      exact (different (g.peak_inj (ha.symm.trans hb))).elim
  have common : ContractibleSpace (WithLowerSet Q) := by
    apply (contractible_iff_id_nullhomotopic _).mpr
    refine ⟨WithLowerSet.toLowerSet center,?_⟩
    have nc : WithLowerSet.map (OrderHom.const Q center) =
        ContinuousMap.const (WithLowerSet Q) (WithLowerSet.toLowerSet center) := by ext p; rfl
    rw [← nc]
    simpa only [WithLowerSet.map_id] using
      lowerSet_homotopic_of_pointwise_le (OrderHom.id : Q →o Q) (OrderHom.const Q center) all
  have reduced := hasCategoricalOpenCover_one_fewer_than_maxima_of_pair (g.peak_max a) (g.peak_max b)
    (fun h => different (g.peak_inj h)) (contractible_pair_union_of_contractible_common_lower common)
  rw [peaks] at reduced
  exact before.2 5 (by decide) reduced

#print axioms corner_peak_has_greatest_mid
#print axioms corner_peak_has_outside_neighbour
#print axioms shared_top_middle_peak_has_common_outside

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.Fork436Layout