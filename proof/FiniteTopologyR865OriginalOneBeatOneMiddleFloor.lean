module

public import FiniteTopologyR865WeakNonBeatTwoMiddleBound
public import FiniteTopologyLSCommutingBeatDeletion
import all FiniteTopologyModernTwoMiddleDeepLink
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenSevenTwoModern

open Topology ObstructionStructure
open private comparablePath_of_contractible_upperSet from FiniteTopologyModernTwoMiddleDeepLink

/-- Deleting a beat point can remove at most one middle point. -/
theorem middle_card_le_succ_of_beat_attachment
    {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    {v d : P} (attached : BeatDominatedBy v d) :
    (middle P).card ≤ (middle {p : P // p ≠ v}).card + 1 := by
  classical
  let Q := {p : P // p ≠ v}
  let previous : Finset P := (middle Q).map ⟨Subtype.val, Subtype.val_injective⟩
  have bound (except : P)
      (carry : ∀ {p : P}, IsMiddle p → p ≠ except →
        ∃ away : p ≠ v, IsMiddle (⟨p, away⟩ : Q)) :
      (middle P).card ≤ (middle Q).card + 1 := by
    have inclusion : middle P ⊆ insert except previous := by
      intro p member
      by_cases same : p = except
      · exact Finset.mem_insert.mpr (Or.inl same)
      · obtain ⟨away, earlier⟩ := carry (mem_middle.mp member) same
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_map.mpr
          ⟨⟨p, away⟩, mem_middle.mpr earlier, rfl⟩))
    exact (Finset.card_le_card inclusion).trans
      ((Finset.card_insert_le _ _).trans (by simp [previous]))
  have fromNeighbors {p : P} (away : p ≠ v)
      (low : ∃ y : Q, y.val < p) (high : ∃ y : Q, p < y.val) :
      ∃ pin : p ≠ v, IsMiddle (⟨p, pin⟩ : Q) :=
    ⟨away, not_isMin_iff.mpr low, not_isMax_iff.mpr high⟩
  by_cases vMiddle : IsMiddle v
  · apply bound v
    intro p middleP away
    obtain ⟨below, bp⟩ := not_isMin_iff.mp middleP.1
    obtain ⟨above, pa⟩ := not_isMax_iff.mp middleP.2
    apply fromNeighbors away
    · by_cases eq : below = v
      · obtain ⟨low, lv⟩ := not_isMin_iff.mp vMiddle.1
        exact ⟨⟨low, lv.ne⟩, lv.trans (eq ▸ bp)⟩
      · exact ⟨⟨below, eq⟩, bp⟩
    · by_cases eq : above = v
      · obtain ⟨high, vh⟩ := not_isMax_iff.mp vMiddle.2
        exact ⟨⟨high, vh.ne.symm⟩, (eq ▸ pa).trans vh⟩
      · exact ⟨⟨above, eq⟩, pa⟩
  · apply bound d
    intro p middleP apart
    have away : p ≠ v := fun eq => vMiddle (eq ▸ middleP)
    obtain ⟨below, bp⟩ := not_isMin_iff.mp middleP.1
    obtain ⟨above, pa⟩ := not_isMax_iff.mp middleP.2
    rcases attached with ⟨vd, least⟩ | ⟨dv, greatest⟩
    · apply fromNeighbors away
      · by_cases eq : below = v
        · exact ⟨⟨d, vd.ne.symm⟩, lt_of_le_of_ne (least p (eq ▸ bp)) apart.symm⟩
        · exact ⟨⟨below, eq⟩, bp⟩
      · by_cases eq : above = v
        · exact ⟨⟨d, vd.ne.symm⟩, (eq ▸ pa).trans vd⟩
        · exact ⟨⟨above, eq⟩, pa⟩
    · apply fromNeighbors away
      · by_cases eq : below = v
        · exact ⟨⟨d, dv.ne⟩, dv.trans (eq ▸ bp)⟩
        · exact ⟨⟨below, eq⟩, bp⟩
      · by_cases eq : above = v
        · exact ⟨⟨d, dv.ne⟩, lt_of_le_of_ne (greatest p (eq ▸ pa)) apart⟩
        · exact ⟨⟨above, eq⟩, pa⟩

private theorem maxima_card_le_of_deleted_nonmaximal
    {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] {v : P} (nonMax : ¬ IsMax v) :
    (maxima P).card ≤ (maxima {p : P // p ≠ v}).card := by
  let Q := {p : P // p ≠ v}
  let keep (p : maxima P) : Q := ⟨p.val, fun eq => nonMax (eq ▸ mem_maxima.mp p.property)⟩
  let carry (p : maxima P) : maxima Q :=
    ⟨keep p, mem_maxima.mpr (fun q pq => (mem_maxima.mp p.property) (show p.val ≤ q.val from pq))⟩
  have injective : Function.Injective carry := fun _ _ eq =>
    Subtype.ext (congrArg (fun q : maxima Q => q.val.val) eq)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective carry injective

/-- The two original one-middle core shapes (3,1,8) and (4,1,7) have
no ordinary-two survivor, independently of the source subdivision depth. -/
theorem no_two_cover_of_one_beat_core_with_one_middle
    {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] {x v : P}
    (beat : UpBeat v ∨ DownBeat v) (clean : NoBeat {p : P // p ≠ v})
    (few : (middle {p : P // p ≠ v}).card ≤ 1) (eight : (maxima {p : P // p ≠ v}).card ≤ 8)
    (point : IsWeakPoint x) (before : HasOrdinaryCategory (WithLowerSet P) 7)
    (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) 2) : False := by
  classical
  have nonBeat : ¬ (UpBeat x ∨ DownBeat x) := by
    intro h
    obtain ⟨e⟩ := beatDeletion_lowerSubdivision_homotopyEquiv h 0
    exact before.2 2 (by decide) (after.of_homotopyEquiv e)
  have different : x ≠ v := fun eq => nonBeat (eq.symm ▸ beat)
  obtain ⟨d, attached⟩ : ∃ d, BeatDominatedBy v d := by
    rcases beat with ⟨d, vd, least⟩ | ⟨d, dv, greatest⟩
    · exact ⟨d, Or.inl ⟨vd, least⟩⟩
    · exact ⟨d, Or.inr ⟨dv, greatest⟩⟩
  have markDominator : d = x := by
    by_contra apart
    obtain ⟨weak, _, _⟩ := attached.commute_weakDeletion apart different point
    have coreBeat := weak_is_beat_of_unique_middle
      (fun p q hp hq => Finset.card_le_one.mp few p (mem_middle.mpr hp) q (mem_middle.mpr hq))
      ⟨x, different⟩ weak
    exact coreBeat.elim (clean ⟨x, different⟩).1 (clean ⟨x, different⟩).2
  have midCap : (middle P).card ≤ 2 := by
    have bound := middle_card_le_succ_of_beat_attachment attached
    omega
  have minimal : IsMin x := by
    rcases nonBeat_weak_extremal_of_middle_le_two midCap point nonBeat with minimal | maximal
    · exact minimal
    · have impossible := ordinary_le_succ_of_maximal_deletion maximal before after
      omega
  have anchored : BeatDominatedBy v x := markDominator ▸ attached
  obtain ⟨xv, greatest⟩ : x < v ∧ ∀ z, z < v → z ≤ x := by
    rcases anchored with ⟨vx, _⟩ | below
    · exact (minimal.not_lt vx).elim
    · exact below
  have vNonmax : ¬ IsMax v := by
    intro maximal
    rcases point with below | above
    · letI := below
      obtain ⟨p⟩ : Nonempty (WithUpperSet {y : P // y < x}) := inferInstance
      exact minimal.not_lt p.ofUpperSet.property
    · obtain ⟨y, xy, outside⟩ : ∃ y : P, x < y ∧ ¬ v ≤ y := by
        by_contra! all
        exact nonBeat (Or.inl ⟨v, xv, all⟩)
      let U := {p : P // x < p}
      let V : U := ⟨v, xv⟩
      let Y : U := ⟨y, xy⟩
      have isolated (q : U) (edge : V ≤ q ∨ q ≤ V) : V = q := by
        rcases edge with le | ge
        · exact Subtype.ext (maximal.eq_of_le le)
        · rcases lt_or_eq_of_le ge with strict | same
          · exact (q.property.not_ge (greatest q.val strict)).elim
          · exact same.symm
      have reach := comparablePath_of_contractible_upperSet above V Y
      have same {z : U} (trace : (comparabilitySetoid U).r V z) : V = z := by
        induction trace with
        | refl => rfl
        | @tail i j _ edge ih => exact isolated j (ih.symm ▸ edge)
      exact outside (congrArg Subtype.val (same reach)).le
  exact no_two_cover_of_at_most_two_middle midCap
    ((maxima_card_le_of_deleted_nonmaximal vNonmax).trans eight) point nonBeat before after

#print axioms middle_card_le_succ_of_beat_attachment
#print axioms no_two_cover_of_one_beat_core_with_one_middle

end FiniteTopology.WeakTwoThirteenSevenTwoModern
