module

public import FiniteTopologyDeepEightMarkedIrreducible436

@[expose] public section

namespace FiniteTopology.DeepEightScreen

open MarkedOrder Topology ObstructionStructure

/-- Conditions on an ordinary core used by the finite layout audit. -/
structure SaturatedEightCore (P : Type*) [PartialOrder P] [Fintype P] : Prop where
  noBeat : NoBeat P
  connected : orderComponentCount P = 1
  peakCount : (maxima P).card = 8
  ordinary : HasOrdinaryCategory (WithLowerSet P) 8

theorem isMax_to_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (label : P ≃o Q) (p : P) : IsMax p ↔ IsMax (label p) := by
  constructor
  · intro maximal q pq
    have edge : p ≤ label.symm q := label.le_iff_le.mp (by simpa using pq)
    simpa using label.le_iff_le.mpr (maximal edge)
  · intro maximal q pq
    exact label.le_iff_le.mp (maximal (label.le_iff_le.mpr pq))

theorem maxima_card_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q] [Fintype P] [Fintype Q]
    (label : P ≃o Q) : (maxima P).card = (maxima Q).card := by
  classical
  let labelMax : (maxima P : Type _) ≃ (maxima Q : Type _) :=
    label.toEquiv.subtypeEquiv fun p => (mem_maxima.trans ((isMax_to_orderIso label p).trans mem_maxima.symm))
  simpa only [Fintype.card_coe] using Fintype.card_congr labelMax

theorem SaturatedEightCore.of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (core : SaturatedEightCore Q) (label : P ≃o Q) : SaturatedEightCore P :=
  ⟨(noBeat_orderIso_iff label).mpr core.noBeat,
    (orderComponentCount_congr label).trans core.connected,
    (maxima_card_of_orderIso label).trans core.peakCount,
    core.ordinary.of_homeomorph (lowerSetHomeomorph label)⟩

/-- A beat-free thirteen-point realization has a connected ordinary core
whose eight maximal points saturate the prescribed ordinary category. -/
theorem saturatedCore_of_beat_free_source (M : MarkedOrder.{0}) [Fintype M.Point]
    (size : Nat.card M.Point = 13) (core : NoBeat M.Point)
    (profile : HasAtlasProfile M 8 2 8 1) : SaturatedEightCore M.Point := by
  classical
  let _ : Nonempty M.Point := ⟨M.mark⟩
  let _ : Nontrivial M.Point := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have notMarkBeat := actual_deep_eight_mark_is_not_beat M profile
  obtain ⟨_, _, linked, endpoints⟩ := profile
  obtain ⟨weak, before, _⟩ := endpoints.holds
  have conn := (orderComponentCount_eq_one_iff_connected M.mark).mp linked
  have noIso := nontrivial_connected_no_isolated M.mark conn
  have minCount := deep_noBeat_minima_ge_three core noIso (firstCoverDenied_of_stable_depth_two before)
  have maxCount : 8 ≤ (maxima M.Point).card :=
    Nat.le_of_not_gt (fun small => before.1.2 _ small categoricalCover_by_maximal_downsets)
  have midCount : 2 ≤ (middle M.Point).card := by
    by_contra! small
    have unique : ∀ a b : M.Point, IsMiddle a → IsMiddle b → a = b :=
      fun a b ha hb => Finset.card_le_one.mp (by omega : (middle M.Point).card ≤ 1)
        a (mem_middle.mpr ha) b (mem_middle.mpr hb)
    exact notMarkBeat (weak_is_beat_of_unique_middle unique M.mark weak)
  have total := card_levels_without_isolated noIso
  rw [← Nat.card_eq_fintype_card, size] at total
  exact ⟨core, linked, by omega, before.1⟩

#print axioms maxima_card_of_orderIso
#print axioms SaturatedEightCore.of_orderIso
#print axioms saturatedCore_of_beat_free_source

end FiniteTopology.DeepEightScreen
