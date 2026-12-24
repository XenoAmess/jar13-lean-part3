module

public import FiniteTopologyR865EndpointOfMarkedProfile
public import FiniteTopologyModernSharpDropProof
import all FiniteTopologyModernSharpDropProof

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum

open Topology

universe u

private theorem categoryDepth_coordinates {P : Type u} [PartialOrder P] [Fintype P]
    [DecidableEq P] {d k : Nat} (profile : OrderCategoryDepthAt P 2 2 d k) :
    2 ≤ d ∧ (k = 0 ↔ d = 2) := by
  obtain ⟨ordinary, _, stable, depth⟩ := profile
  constructor
  · by_contra! small
    exact stable.2 0 d small ordinary.1
  · rw [← depth]
    exact leastStableSubdivisionDepth_eq_zero_iff stable ordinary

theorem changed_profile_excludes_beat {P : Type u} [PartialOrder P] [Fintype P]
    [DecidableEq P] {point : P} {a i b j : Nat}
    (before : OrderCategoryDepthAt P 2 2 a i)
    (after : OrderCategoryDepthAt {x : P // x ≠ point} 2 2 b j)
    (different : (a, i) ≠ (b, j)) : ¬ (UpBeat point ∨ DownBeat point) := by
  intro beat
  have unchanged := (orderCategoryDepthAt_iff_of_beatDeletion beat).mp before
  exact different (Prod.ext (unchanged.1.unique after.1)
    (unchanged.2.2.2.symm.trans after.2.2.2))

private theorem bipartite_card (a : Nat) : Nat.card (BipartiteTwoOrder a) = a + 2 := by
  rw [Nat.card_eq_fintype_card]
  change Fintype.card (Fin 2 ⊕ Fin a) = _
  simp [Nat.add_comm]

/-- At the near-minimum source size, the previous two-fold rigidity result forces
ordinary category nine and first depth one. -/
theorem source_nine_shallow_of_realized_high_source {a i b j : Nat}
    (high : 9 ≤ a) (actual : ConnectedWeakTwoNonDiagonalProfileAt 13 a i b j) :
    a = 9 ∧ i = 1 := by
  obtain ⟨different, P, _, _, _, point, size, connected, weak, before, after⟩ := actual
  have reaches := (orderComponentCount_eq_one_iff_connected point).mp connected
  have nonbeat := changed_profile_excludes_beat before after different
  obtain ⟨t, first, z, second, ⟨label⟩⟩ :=
    two_beatDeletions_to_bipartite_of_nonbeat_weak_add_four
      weak nonbeat point reaches (show 2 ≤ a by omega) before.1 (by omega)
  have cardFirst := deletedCard_add_one t
  have cardSecond := deletedCard_add_one z
  have cardCore := (Nat.card_congr label.toEquiv).trans (bipartite_card a)
  have ordinaryEq : a = 9 := by omega
  obtain ⟨weakCore, stableCore, ordinaryCore⟩ :=
    bipartiteTwoOrder_categoryTriple a (show 2 ≤ a by omega)
  have byOne := (leastStableSubdivisionDepth_le_iff stableCore 1).mpr
    ⟨bipartiteTwoOrder_firstSubdivision_cover_two a, stableCore.2 1⟩
  have notZero : leastStableSubdivisionDepth stableCore ≠ 0 := by
    intro zero
    have ordinaryTwo := (leastStableSubdivisionDepth_eq_zero_iff stableCore ordinaryCore).mp zero
    omega
  have coreProfile : OrderCategoryDepthAt (BipartiteTwoOrder a) 2 2 a 1 :=
    ⟨ordinaryCore, weakCore, stableCore, by omega⟩
  have profile := (orderCategoryDepthAt_iff_of_beatDeletion first).mpr
    ((orderCategoryDepthAt_iff_of_beatDeletion second).mpr (coreProfile.of_orderIso label))
  exact ⟨ordinaryEq, before.2.2.2.symm.trans profile.2.2.2⟩

theorem ordinary_and_zero_depth_coordinates {a i b j : Nat}
    (actual : ConnectedWeakTwoNonDiagonalProfileAt 13 a i b j) :
    2 ≤ a ∧ 2 ≤ b ∧ (i = 0 ↔ a = 2) ∧ (j = 0 ↔ b = 2) := by
  obtain ⟨_, P, _, _, _, point, _, _, _, before, after⟩ := actual
  obtain ⟨sourceLow, sourceZero⟩ := categoryDepth_coordinates before
  obtain ⟨targetLow, targetZero⟩ := categoryDepth_coordinates after
  exact ⟨sourceLow, targetLow, sourceZero, targetZero⟩

theorem source_ordinary_le_nine_of_realized {a i b j : Nat}
    (actual : ConnectedWeakTwoNonDiagonalProfileAt 13 a i b j) :
    a ≤ 9 := by
  by_contra! large
  have exactNine := (source_nine_shallow_of_realized_high_source (by omega) actual).1
  omega

#print axioms source_nine_shallow_of_realized_high_source
#print axioms ordinary_and_zero_depth_coordinates
#print axioms source_ordinary_le_nine_of_realized

end FiniteTopology.MarkedOrder.R865EndpointSpectrum
