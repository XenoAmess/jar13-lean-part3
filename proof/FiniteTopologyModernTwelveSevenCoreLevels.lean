module

public import FiniteTopologyModernTwelveSevenDeepFibre

public section

set_option linter.style.haveILetI false

/-! Size and layer bounds for the two larger ordinary cores of the actual deep-seven fibre. -/
namespace FiniteTopology.MarkedOrder

open Topology ObstructionStructure

/-- A connected beat-free ordinary-seven order of depth two has at least three
minimal and seven maximal points. Its minimal, maximal, and middle levels partition it. -/
theorem deep_seven_ordinary_core_levels {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    (noBeat : NoBeat P) (connected : orderComponentCount P = 1)
    (profile : OrderCategoryDepthAt P 2 2 7 2) :
    3 ≤ (minima P).card ∧ 7 ≤ (maxima P).card ∧
      (minima P).card + (maxima P).card + (middle P).card = Fintype.card P := by
  classical
  have maximaBound : 7 ≤ (maxima P).card :=
    Nat.le_of_not_gt (fun small => profile.1.2 _ small categoricalCover_by_maximal_downsets)
  have cardMax := Finset.card_le_univ (maxima P)
  letI : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨base⟩ : Nonempty P := inferInstance
  have linked := (orderComponentCount_eq_one_iff_connected base).mp connected
  have noIso := nontrivial_connected_no_isolated base linked
  refine ⟨deep_noBeat_minima_ge_three noBeat noIso (firstCoverDenied_of_stable_depth_two profile),
    maximaBound, ?_⟩
  have total := card_levels_without_isolated noIso
  omega

/-- The only possible layer counts in the eleven-point core case are the
three ordered triples returned here. The coordinates are minima, maxima, and middle. -/
theorem deep_seven_eleven_point_core_levels {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    (noBeat : NoBeat P) (connected : orderComponentCount P = 1)
    (profile : OrderCategoryDepthAt P 2 2 7 2) (size : Fintype.card P = 11) :
    let levels := ((minima P).card, (maxima P).card, (middle P).card)
    levels = (3, 7, 1) ∨ levels = (3, 8, 0) ∨ levels = (4, 7, 0) := by
  classical
  obtain ⟨lower, upper, total⟩ := deep_seven_ordinary_core_levels noBeat connected profile
  simp only [Prod.mk.injEq]
  omega

/-- The only possible layer counts in the twelve-point core case are the
six ordered triples returned here. The coordinates are minima, maxima, and middle. -/
theorem deep_seven_twelve_point_core_levels {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    (noBeat : NoBeat P) (connected : orderComponentCount P = 1)
    (profile : OrderCategoryDepthAt P 2 2 7 2) (size : Fintype.card P = 12) :
    let levels := ((minima P).card, (maxima P).card, (middle P).card)
    levels = (3, 7, 2) ∨ levels = (3, 8, 1) ∨ levels = (3, 9, 0) ∨
      levels = (4, 7, 1) ∨ levels = (4, 8, 0) ∨ levels = (5, 7, 0) := by
  classical
  obtain ⟨lower, upper, total⟩ := deep_seven_ordinary_core_levels noBeat connected profile
  simp only [Prod.mk.injEq]
  omega

#print axioms deep_seven_ordinary_core_levels
#print axioms deep_seven_eleven_point_core_levels
#print axioms deep_seven_twelve_point_core_levels

end FiniteTopology.MarkedOrder