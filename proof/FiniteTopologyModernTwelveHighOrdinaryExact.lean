module

public import FiniteTopologyModernSharpCatalogueBridge
public import FiniteTopologyModernWeakInsertionBoundary
public import FiniteTopologyDeepEightElevenPointModel

public section

set_option linter.style.haveILetI false

/-! The full high-ordinary-source fibre of the marked twelve-point catalogue. -/
namespace FiniteTopology.MarkedOrder.ShallowEight

open Topology
universe u

private theorem delete_card_add_one {P : Type u} [Finite P] (x : P) :
    Nat.card {y : P // y ≠ x} + 1 = Nat.card P := by
  classical
  letI := Fintype.ofFinite P
  letI : Nonempty P := ⟨x⟩
  simp only [Nat.card_eq_fintype_card, ne_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  exact Nat.sub_add_cancel (Fintype.card_pos (α := P))

private theorem bipartite_card (a : Nat) : Nat.card (BipartiteTwoOrder a) = a + 2 := by
  rw [Nat.card_eq_fintype_card]
  change Fintype.card (Fin 2 ⊕ Fin a) = _
  simp [Nat.add_comm]

private theorem bipartite_profile (a : Nat) (high : 3 ≤ a) :
    OrderCategoryDepthAt (BipartiteTwoOrder a) 2 2 a 1 := by
  obtain ⟨weak, stable, ordinary⟩ := bipartiteTwoOrder_categoryTriple a (by omega)
  refine ⟨ordinary, weak, stable, ?_⟩
  have notZero : leastStableSubdivisionDepth stable ≠ 0 := fun zero =>
    (show a ≠ 2 by omega) ((leastStableSubdivisionDepth_eq_zero_iff stable ordinary).mp zero)
  have upper := (leastStableSubdivisionDepth_le_iff stable 1).mpr
    ⟨bipartiteTwoOrder_firstSubdivision_cover_two a, stable.2 1⟩
  omega

/-- At eleven points, a deep ordinary-eight target cannot come from a nonbeat weak
insertion. The R970 extremal model applies after ruling out a surviving beat point. -/
theorem weak_insertion_over_eleven_point_deep_eight_is_beat
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    (point : IsWeakPoint x) (base : P) (connected : ∀ y, (comparabilitySetoid P).r y base)
    (size : Nat.card P = 12) {j : Nat} (deep : 2 ≤ j)
    (after : letI := Fintype.ofFinite P
      letI := Classical.decEq P
      OrderCategoryDepthAt {y : P // y ≠ x} 2 2 8 j) : UpBeat x ∨ DownBeat x := by
  classical
  letI : Fintype P := Fintype.ofFinite _
  let Q := {y : P // y ≠ x}
  obtain ⟨q, reaches⟩ := weakPoint_delete_connected point connected
  have qCard : Nat.card Q = 11 := by
    have count : Nat.card Q + 1 = Nat.card P := delete_card_add_one x
    omega
  letI : Nonempty Q := ⟨q⟩
  letI : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have core : NoBeat Q := by
    intro t
    apply not_or.mp
    intro beat
    have profile := (orderCategoryDepthAt_iff_of_beatDeletion beat).mp after
    have qConn := orderComponentCount_eq_one_of_connected q reaches
    have reducedConn := (orderComponentCount_beatFold beat).symm.trans qConn
    obtain ⟨r, _, _⟩ := beatDeletion_orderRetract beat
    have linked := (orderComponentCount_eq_one_iff_connected (r q)).mp reducedConn
    have nextCard := delete_card_add_one t
    obtain ⟨label⟩ := connected_ordinary_minimum_isomorphic
      {y : Q // y ≠ t} (r q) linked (by decide) (by omega) profile.1
    have shallow := (bipartite_profile 8 (by decide)).of_orderIso label
    have onlyOne := profile.2.2.2.symm.trans shallow.2.2.2
    omega
  have failed : ¬ HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision Q)) 2 := by
    intro cover
    have upper := (leastStableSubdivisionDepth_le_iff after.2.2.1 1).mpr
      ⟨cover, after.2.2.1.2 1⟩
    rw [after.2.2.2] at upper
    omega
  have finiteSize : Fintype.card Q = 11 := by
    simpa only [Nat.card_eq_fintype_card] using qCard
  obtain ⟨r, many, fits, ⟨label⟩⟩ := eleven_point_deep_eight_is_extremal
    Q core (nontrivial_connected_no_isolated q reaches) after.1 finiteSize failed
  exact weakPoint_isBeat_of_delete_heightLEOne_noUniqueCommonNeighbor label
    DepthTwoExtremalOrder.height (DepthTwoExtremalOrder.noUniqueCommonStrictPredecessor 8 r)
    (DepthTwoExtremalOrder.noUniqueCommonStrictSuccessor many fits) point

private theorem forced_drop (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 12) {a i b j : Nat} (high : 8 ≤ a)
    (actual : HasAtlasProfile M a i b j) : a = 8 ∧ b < 8 := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  obtain ⟨different, _, connected, ends⟩ := actual
  obtain ⟨point, before, after⟩ := ends.holds
  have reaches := (orderComponentCount_eq_one_iff_connected M.mark).mp connected
  have nonbeat : ¬ (UpBeat M.mark ∨ DownBeat M.mark) := by
    intro beat
    have unchanged := (orderCategoryDepthAt_iff_of_beatDeletion beat).mp before
    exact different (Prod.ext (unchanged.1.unique after.1)
      (unchanged.2.2.2.symm.trans after.2.2.2))
  obtain ⟨t, first, u, second, ⟨label⟩⟩ :=
    two_beatDeletions_to_bipartite_of_nonbeat_weak_add_four point nonbeat M.mark reaches (by omega)
      before.1 (by omega)
  have sourceCard := delete_card_add_one t
  have coreCard := delete_card_add_one u
  have cardIso := (Nat.card_congr label.toEquiv).trans (bipartite_card a)
  have eight : a = 8 := by omega
  have shallow := (orderCategoryDepthAt_iff_of_beatDeletion first).mpr
    ((orderCategoryDepthAt_iff_of_beatDeletion second).mpr ((bipartite_profile a (by omega)).of_orderIso label))
  have firstDepth : i = 1 := before.2.2.2.symm.trans shallow.2.2.2
  have less : b < 8 := by
    by_contra! large
    let Q := {y : M.Point // y ≠ M.mark}
    obtain ⟨q, survives⟩ := weakPoint_delete_connected point reaches
    have survivorCard : Nat.card Q = 11 := by
      have count : Nat.card Q + 1 = Nat.card M.Point := delete_card_add_one M.mark
      omega
    have lower := connected_ordinary_add_two_le_card Q q survives (by omega) after.1
    by_cases last : b = 9
    · obtain ⟨bipartite⟩ := connected_ordinary_minimum_isomorphic Q q survives
        (by omega) (by omega) after.1
      exact nonbeat (weakPoint_isBeat_of_delete_bipartiteTwoOrder (by omega) bipartite point)
    · have targetEight : b = 8 := by omega
      have notZero : j ≠ 0 := fun h =>
        (show b ≠ 2 by omega) ((leastStableSubdivisionDepth_eq_zero_iff after.2.2.1 after.1).mp
          (after.2.2.2.trans h))
      have notOne : j ≠ 1 := fun h =>
        different (Prod.ext (eight.trans targetEight.symm) (firstDepth.trans h.symm))
      have endpoint : OrderCategoryDepthAt Q 2 2 8 j := by
        simpa only [← targetEight] using after
      exact nonbeat (weak_insertion_over_eleven_point_deep_eight_is_beat
        point M.mark reaches size (by omega) endpoint)
  exact ⟨eight, less⟩

/-- Every actual marked twelve-point transition whose source ordinary category is at least
eight belongs to precisely one of the three explicit rows. -/
theorem exact_high_ordinary_source (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 12) {a i b j : Nat} (high : 8 ≤ a) :
    HasAtlasProfile M a i b j ↔ a = 8 ∧
      ∃! slot : Fin 3, b = slot.val + 5 ∧ i = 1 ∧ j = 1 ∧
        ∃ iso : CategoryOrder (order slot) ≃o M.Point, iso (Fin.last 11) = M.mark := by
  constructor
  · intro actual
    obtain ⟨eight, drop⟩ := forced_drop M size high actual
    exact ⟨eight, (exact_strict_ordinary_eight M size drop).mp (eight ▸ actual)⟩
  · rintro ⟨rfl, slot, ⟨value, beforeDepth, afterDepth, iso, pin⟩, _⟩
    rw [value, beforeDepth, afterDepth]
    exact (exact_twelve slot M size).mpr ⟨iso, pin⟩

#print axioms weak_insertion_over_eleven_point_deep_eight_is_beat
#print axioms exact_high_ordinary_source

end FiniteTopology.MarkedOrder.ShallowEight