module

public import FiniteTopologyR865OriginalOneBeatOneMiddleFloor
public import ThirteenOneBeatCoreShape
public import FiniteTopologySharpRiseElementary
import all FiniteTopologyModernSharpDropProof
import all FiniteTopologySmallLSComponents
import all FiniteTopologyLSWeakDeletionOrdinaryExtremal
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenSevenTwoModern

open Topology ObstructionStructure
open ThirteenNoBeatLayout.OneBeatCore (noBeat_two_minima_not_one_middle)
open private beatDeletion_ordinary_connected not_isolated_of_connected from FiniteTopologyModernSharpDropProof

universe u

theorem original_one_beat_core_level_counts_add_six
    {P : Type u} [PartialOrder P] [Finite P] {a : Nat} (two : 2 ≤ a)
    (size : Nat.card P = a+6) (base : P) (conn : ∀ y, (comparabilitySetoid P).r y base)
    (ordinary : HasOrdinaryCategory (WithLowerSet P) a) {x t : P}
    (point : IsWeakPoint x) (nonBeat : ¬ (UpBeat x ∨ DownBeat x)) (beat : UpBeat t ∨ DownBeat t)
    (core : NoBeat {y : P // y ≠ t}) :
    letI : Fintype {y : P // y ≠ t} := Fintype.ofFinite _
    let Q := {y : P // y ≠ t}
    ((minima Q).card = 3 ∧ (middle Q).card = 1 ∧ (maxima Q).card = a+1) ∨
    ((minima Q).card = 2 ∧ (middle Q).card = 2 ∧ (maxima Q).card = a+1) ∨
    ((minima Q).card = 4 ∧ (middle Q).card = 1 ∧ (maxima Q).card = a) ∨
    ((minima Q).card = 3 ∧ (middle Q).card = 2 ∧ (maxima Q).card = a) ∨
    ((minima Q).card = 2 ∧ (middle Q).card = 3 ∧ (maxima Q).card = a) := by
  classical
  let Q := {y : P // y ≠ t}
  letI : Fintype Q := Fintype.ofFinite _
  change ((minima Q).card = 3 ∧ (middle Q).card = 1 ∧ (maxima Q).card = a+1) ∨
    ((minima Q).card = 2 ∧ (middle Q).card = 2 ∧ (maxima Q).card = a+1) ∨
    ((minima Q).card = 4 ∧ (middle Q).card = 1 ∧ (maxima Q).card = a) ∨
    ((minima Q).card = 3 ∧ (middle Q).card = 2 ∧ (maxima Q).card = a) ∨
    ((minima Q).card = 2 ∧ (middle Q).card = 3 ∧ (maxima Q).card = a)
  obtain ⟨reduced, y, reaches⟩ := beatDeletion_ordinary_connected base conn beat ordinary
  have card : Nat.card Q + 1 = Nat.card P := deletedCard_add_one t
  haveI : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have noIso := not_isolated_of_connected y reaches
  have minGe : 2 ≤ (minima Q).card := minima_card_ge_two core noIso
  have maxGe : a ≤ (maxima Q).card := Nat.le_of_not_gt fun bad =>
    reduced.2 _ bad (hasCategoricalOpenCover_maxima Q)
  have taller : ¬ HeightLEOne Q := by
    intro graph
    have noWeak : NoWeakPoint Q := fun z weak =>
      (weakPoint_isBeat_of_heightLEOne graph weak).elim (core z).1 (core z).2
    exact nonBeat (weakPoint_isBeat_of_delete_beat_heightLEOne_noWeakPoints beat graph noWeak point)
  have middlePos : 0 < (middle Q).card := by
    have chain : ∃ u v w : Q, u < v ∧ v < w := by
      by_contra none
      exact taller (fun {_ _ _} l r => none ⟨_, _, _, l, r⟩)
    obtain ⟨u, v, w, uv, vw⟩ := chain
    exact Finset.card_pos.mpr ⟨v, mem_middle.mpr ⟨fun h => h.not_lt uv, fun h => h.not_lt vw⟩⟩
  have notSingle (h : (minima Q).card = 2) : (middle Q).card ≠ 1 :=
    noBeat_two_minima_not_one_middle core h
  have sum := ObstructionStructure.level_card_sum (P := Q) noIso
  rw [← Nat.card_eq_fintype_card] at sum
  by_cases minTwo : (minima Q).card = 2
  · have midGe : 2 ≤ (middle Q).card := by have only := notSingle minTwo; omega
    omega
  · omega

#print axioms original_one_beat_core_level_counts_add_six

end FiniteTopology.WeakTwoThirteenSevenTwoModern
