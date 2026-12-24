module

public import FiniteTopologyModernDominatedLowerTwoStars
public import FiniteTopologyDeepEightOneBeatNormalForm

@[expose] public section

set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder

open Topology ObstructionStructure

private theorem middle_is_beat_of_height_one_deletion {P : Type*} [PartialOrder P]
    {removed point : P} (height : HeightLEOne {p : P // p ≠ removed})
    (removedBeat : UpBeat removed ∨ DownBeat removed) (place : IsMiddle point) :
    UpBeat point ∨ DownBeat point := by
  classical
  by_cases same : point = removed
  · exact same.symm ▸ removedBeat
  let u : {p : P // p ≠ removed} := ⟨point,same⟩
  have extremal : IsMin u ∨ IsMax u := by
    by_contra! neither
    obtain ⟨a,low⟩ := not_isMin_iff.mp neither.1
    obtain ⟨b,high⟩ := not_isMax_iff.mp neither.2
    exact height low high
  rcases extremal with low | high
  · right
    obtain ⟨p,pp⟩ := not_isMin_iff.mp place.1
    have only (q : P) (qp : q < point) : q = removed := by
      by_contra away
      exact low.not_lt (show (⟨q,away⟩ : {p : P // p ≠ removed}) < u from qp)
    exact ⟨removed,only p pp ▸ pp,fun q qp => (only q qp).le⟩
  · left
    obtain ⟨p,pp⟩ := not_isMax_iff.mp place.2
    have only (q : P) (pq : point < q) : q = removed := by
      by_contra away
      exact high.not_lt (show u < (⟨q,away⟩ : {p : P // p ≠ removed}) from pq)
    exact ⟨removed,only p pp ▸ pp,fun q pq => (only q pq).ge⟩

private theorem retained_beat_dominated_of_incomparable {P : Type*} [PartialOrder P]
    {y : P} (z : {p : P // p ≠ y}) (offY : ¬ y ≤ z.val) (offZ : ¬ z.val ≤ y)
    (beat : UpBeat z ∨ DownBeat z) : ∃ d : P, BeatDominatedBy z.val d := by
  rcases beat with ⟨d,zd,least⟩ | ⟨d,dz,greatest⟩
  · exact ⟨d.val,Or.inl ⟨zd,fun p zp =>
      least ⟨p,fun eq => offZ (eq ▸ zp.le)⟩ (show z < _ from zp)⟩⟩
  · exact ⟨d.val,Or.inr ⟨dz,fun p pz =>
      greatest ⟨p,fun eq => offY (eq ▸ pz.le)⟩ (show _ < z from pz)⟩⟩

/-- The strict link of a weak mark is split between the two incomparable
points below it, including one shared strict predecessor. -/
def SplitsStrictLower {P : Type*} [PartialOrder P] (mark a b : P) : Prop :=
  a < mark ∧ b < mark ∧ ¬ a ≤ b ∧ ¬ b ≤ a ∧
    (∀ q : P, q < mark → q ≤ a ∨ q ≤ b) ∧ (∃! q : P, q < a ∧ q < b)

/-- The strict link of a weak mark is split between the two incomparable
points above it, including one shared strict successor. -/
def SplitsStrictUpper {P : Type*} [PartialOrder P] (mark a b : P) : Prop :=
  mark < a ∧ mark < b ∧ ¬ b ≤ a ∧ ¬ a ≤ b ∧
    (∀ q : P, mark < q → a ≤ q ∨ b ≤ q) ∧ (∃! q : P, a < q ∧ b < q)

/-- If two successive ordinary beat deletions leave a height-one order, the
second deleted vertex can be chosen to be the other center of the marked
link. Both deleted vertices are dominated by the mark in the original source. -/
theorem twelve_deep_seven_choose_split_centers (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 12) {b j : Nat} (actual : HasAtlasProfile M 7 2 b j)
    (y : M.Point) (first : UpBeat y ∨ DownBeat y)
    (z : {p : M.Point // p ≠ y}) (second : UpBeat z ∨ DownBeat z)
    (height : HeightLEOne {p : {p : M.Point // p ≠ y} // p ≠ z}) :
    ∃ u : {p : M.Point // p ≠ y}, BeatDominatedBy y M.mark ∧ BeatDominatedBy u.val M.mark ∧
      (SplitsStrictLower M.mark y u.val ∨ SplitsStrictUpper M.mark y u.val) := by
  classical
  let Q := {p : M.Point // p ≠ y}
  letI : Fintype M.Point := Fintype.ofFinite _
  have yDominated : BeatDominatedBy y M.mark := by
    obtain ⟨d, h⟩ : ∃ d, BeatDominatedBy y d := by
      rcases first with ⟨d,h⟩ | ⟨d,h⟩
      · exact ⟨d,Or.inl h⟩
      · exact ⟨d,Or.inr h⟩
    exact twelve_seven_two_beat_dominated_by_mark M size actual h ▸ h
  have forDomination := actual
  have noMarkBeat := actual.mark_nonbeat M
  obtain ⟨_,_,_,endpoints⟩ := actual
  have weak := endpoints.holds.1
  obtain ⟨center,hcenter⟩ : ∃ u : Q, IsMiddle u := by
    by_contra! none
    have h : HeightLEOne Q := fun {a b c} ab bc =>
      none b ⟨fun low => low.not_lt ab,fun high => high.not_lt bc⟩
    exact noMarkBeat (weak_is_beat_of_height_one_dominated_parent yDominated h weak)
  have only (v : Q) (mv : IsMiddle v) : v = center :=
    at_most_one_middle_beat_of_height_one_deletion height second v center mv hcenter
  have retained := middle_is_beat_of_height_one_deletion height second hcenter
  rcases weak with lower | upper
  · have split : SplitsStrictLower M.mark y center.val :=
      lower_link_after_dominated_insertion_is_two_stars center only yDominated
        (fun down => noMarkBeat (Or.inr down)) lower
    obtain ⟨o,dominates⟩ :=
      retained_beat_dominated_of_incomparable center split.2.2.1 split.2.2.2.1 retained
    exact ⟨center,yDominated,twelve_seven_two_beat_dominated_by_mark M size forDomination dominates ▸
      dominates,Or.inl split⟩
  · let P := M.Pointᵒᵈ
    let x' : P := OrderDual.toDual M.mark
    let y' : P := OrderDual.toDual y
    let center' : {p : P // p ≠ y'} := ⟨OrderDual.toDual center.val,center.property⟩
    have unique (u : {p : P // p ≠ y'}) (middle : IsMiddle u) : u = center' :=
      Subtype.ext (congrArg Subtype.val (only ⟨OrderDual.ofDual u.val,u.property⟩ middle.symm))
    have split : SplitsStrictUpper M.mark y center.val :=
      lower_link_after_dominated_insertion_is_two_stars center' unique yDominated.symm
        (fun up => noMarkBeat (Or.inl up))
        ((contractible_upperSet_orderDual_iff {p : M.Point // M.mark < p}).mpr upper)
    obtain ⟨o,dominates⟩ :=
      retained_beat_dominated_of_incomparable center split.2.2.2.1 split.2.2.1 retained
    exact ⟨center,yDominated,twelve_seven_two_beat_dominated_by_mark M size forDomination dominates ▸
      dominates,Or.inr split⟩

/-- The core reached by two ordinary beat deletions of an actual depth-two
ordinary-seven source at twelve points has height at most one. -/
theorem twelve_deep_seven_two_beat_core_height_one (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 12) {b j : Nat} (actual : HasAtlasProfile M 7 2 b j)
    (y : M.Point) (first : UpBeat y ∨ DownBeat y)
    (z : {p : M.Point // p ≠ y}) (second : UpBeat z ∨ DownBeat z) :
    HeightLEOne {p : {p : M.Point // p ≠ y} // p ≠ z} := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  let Q := {p : M.Point // p ≠ y}
  let R := {p : Q // p ≠ z}
  have countQ : Nat.card Q = 11 := by
    have count : Nat.card Q + 1 = Nat.card M.Point := deleteNatCard_add_one y
    omega
  have countR : Nat.card R = 10 := by
    have count : Nat.card R + 1 = Nat.card Q := deleteNatCard_add_one z
    omega
  obtain ⟨_,_,connected,ends⟩ := actual
  have positive := ends.holds.2.1
  have parent := (orderCategoryDepthAt_iff_of_beatDeletion first).mp positive
  have profile := (orderCategoryDepthAt_iff_of_beatDeletion second).mp parent
  have connectedQ : orderComponentCount Q = 1 := (orderComponentCount_beatFold first).symm.trans connected
  have connectedR : orderComponentCount R = 1 := (orderComponentCount_beatFold second).symm.trans connectedQ
  have clean : NoBeat R := by
    by_contra further
    simp only [NoBeat, not_forall, not_and_or, not_not] at further
    obtain ⟨u,beat⟩ := further
    let U := {p : R // p ≠ u}
    have smaller := (orderCategoryDepthAt_iff_of_beatDeletion beat).mp profile
    have linked := (orderComponentCount_beatFold beat).symm.trans connectedR
    obtain ⟨_,_,_,_,_,minimum,maximum,_⟩ :=
      deep_ordinary_beat_core_at_least_add_three (by decide) (by decide) linked smaller
    have count : Nat.card U + 1 = Nat.card R := deleteNatCard_add_one u
    rw [countR] at count
    have nine : Nat.card U = 9 := Nat.succ.inj (show (Nat.card U).succ = (9 : Nat).succ from count)
    have actualNine : Fintype.card U = 9 :=
      (Nat.card_eq_fintype_card (α := U)).symm.trans nine
    have ten : 10 ≤ Fintype.card U := minimum.trans maximum
    exact (by decide : ¬ (10 ≤ 9)) (actualNine ▸ ten)
  letI : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨point⟩ : Nonempty R := inferInstance
  have noIso := nontrivial_connected_no_isolated point
    ((orderComponentCount_eq_one_iff_connected point).mp connectedR)
  have exactSize : Fintype.card R = 10 := Nat.card_eq_fintype_card.symm.trans countR
  obtain ⟨r,_,_,⟨labels⟩⟩ := deep_ordinary_add_three_is_extremal R clean noIso (by decide)
    profile.1 exactSize (firstCoverDenied_of_stable_depth_two profile)
  intro a b c ab bc
  exact DepthTwoExtremalOrder.height (labels.lt_iff_lt.mpr ab) (labels.lt_iff_lt.mpr bc)

/-- In the two-beat branch of the actual deep-seven fibre, both removed
vertices can be chosen as the centers of the marked strict link. -/
theorem twelve_deep_seven_two_beat_splits (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 12) {b j : Nat} (actual : HasAtlasProfile M 7 2 b j)
    (y : M.Point) (first : UpBeat y ∨ DownBeat y)
    (z : {p : M.Point // p ≠ y}) (second : UpBeat z ∨ DownBeat z) :
    ∃ u : {p : M.Point // p ≠ y}, BeatDominatedBy y M.mark ∧ BeatDominatedBy u.val M.mark ∧
      (SplitsStrictLower M.mark y u.val ∨ SplitsStrictUpper M.mark y u.val) :=
  twelve_deep_seven_choose_split_centers M size actual y first z second
    (twelve_deep_seven_two_beat_core_height_one M size actual y first z second)

#print axioms twelve_deep_seven_two_beat_core_height_one
#print axioms twelve_deep_seven_two_beat_splits
#print axioms twelve_deep_seven_choose_split_centers

end FiniteTopology.MarkedOrder