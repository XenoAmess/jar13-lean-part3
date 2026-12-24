module

public import FiniteTopology
public import FiniteTopologyLS
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSWeakDeletionHeightOneBeatCore
public import FiniteTopologyLSWeakDeletionHighTargetAddSeven
public import FiniteTopologyLSWeakDeletionHighTargetBoundaryShape
public import FiniteTopologyLSWeakDeletionHighTargetOneMiddleThreeMinima
public import FiniteTopologyLSWeakDeletionHighTargetOneMiddleTight
public import FiniteTopologyLSWeakDeletionHighTargetRetractAddFive
public import FiniteTopologyLSWeakDeletionHighTargetRetractMiddle
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyLSWeakDeletionHighTargetThreeMiddle
public import FiniteTopologyLSWeakDeletionHighTargetThreeMinimaTwoMiddle
public import FiniteTopologyLSWeakDeletionOrdinaryExtremal
public import FiniteTopologyObstructionStructure
public import FiniteTopologyOrderComponents
public import FiniteTopologySharpRiseElementary
public import FiniteTopologySmallLSComponents
public import FiniteTopologyStructure
public import FiniteTopologyWeakPointGraph
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u

/-- At source size b+7, the survivor has no beat points and its layers
(minima, middle points, maxima) have one of the six displayed sizes. -/
theorem target_layer_shape_of_weakDeletion_rise_add_seven
    {P : Type u} [PartialOrder P] [Finite P] {x : P} (weak : IsWeakPoint x)
    (connected : orderComponentCount P = 1)
    [Fintype {y : P // y ≠ x}] {a b : Nat} (bLow : 2 ≤ b)
    (size : Nat.card P ≤ b + 7)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet {y : P // y ≠ x}) b) (rise : a < b) :
    let Q := {y : P // y ≠ x}
    NoBeat Q ∧ ((minima Q).card, (middle Q).card, (maxima Q).card) ∈
      ({(4, 1, b + 1), (2, 3, b + 1), (2, 4, b), (3, 2, b + 1),
        (3, 3, b), (4, 2, b)} : Finset (Nat × Nat × Nat)) := by
  classical
  let Q := {y : P // y ≠ x}
  let diagram : WeakDeletionOrderRetract x Q := WeakDeletionOrderRetract.identity x
  have core := noBeat_target_of_weakDeletion_rise_add_seven weak connected bLow size before after rise
  have minSize := connected_card_ge_targetOrdinary_add_seven_of_weakDeletion_rise
    weak connected bLow before after rise
  have cardQ := deletedCard_add_one x
  change Nat.card Q + 1 = Nat.card P at cardQ
  obtain ⟨q, reachQ⟩ := diagram.exists_reach weak connected
  have allReach (y z : Q) : (comparabilitySetoid Q).r y z :=
    (comparabilitySetoid Q).trans (reachQ y) ((comparabilitySetoid Q).symm (reachQ z))
  letI : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have noIsolated := not_isolated_of_connected q reachQ
  have minCount : 2 ≤ (minima Q).card := minima_card_ge_two core noIsolated
  have maxCount : b ≤ (maxima Q).card := Nat.le_of_not_gt
    fun less => after.2 _ less (hasCategoricalOpenCover_maxima Q)
  have total := ObstructionStructure.level_card_sum noIsolated
  rw [← Nat.card_eq_fintype_card] at total
  have positive : 0 < (middle Q).card := by
    apply Nat.pos_of_ne_zero
    intro none
    have height : HeightLEOne Q := fun {_ v _} uv vw => by
      have hmid : v ∈ middle Q :=
        mem_middle.mpr ⟨fun minimum => minimum.not_lt uv, fun maximum => maximum.not_lt vw⟩
      rw [Finset.card_eq_zero.mp none] at hmid
      simp at hmid
    have sourcePath := (orderComponentCount_eq_one_iff_connected x).mp connected
    exact after.2 _ rise (hasCategoricalOpenCover_of_weakDeletion_heightLEOne_retract
      x weak sourcePath diagram.embed diagram.retract diagram.fixed height before.1)
  change NoBeat Q ∧ ((minima Q).card, (middle Q).card, (maxima Q).card) ∈
    ({(4, 1, b + 1), (2, 3, b + 1), (2, 4, b), (3, 2, b + 1),
      (3, 3, b), (4, 2, b)} : Finset (Nat × Nat × Nat))
  refine ⟨core, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  have contradiction_of_separation
      (separation : ∀ {u v : Q}, IsMax u → IsMax v → u ≠ v →
        ∀ {U : Set (WithLowerSet P)}, WithLowerSet.toLowerSet (diagram.toSource u) ∈ U →
          WithLowerSet.toLowerSet (diagram.toSource v) ∈ U → ¬ IsCategoricalOpen U) : False :=
    (not_le.mpr rise) (maxCount.trans
      (maxima_card_le_of_separating_weakDeletion_charts diagram separation before.1))
  by_cases one : (middle Q).card ≤ 1
  · obtain ⟨m, hm⟩ := Finset.card_pos.mp positive
    have only (y : Q) (ym : IsMiddle y) : y = m :=
      Finset.card_le_one.mp one y (mem_middle.mpr ym) m hm
    have minFour : 4 ≤ (minima Q).card := by
      by_contra! few
      exact after.2 _ rise (hasCategoricalOpenCover_of_weakDeletion_retract_one_middle_three_minima
        diagram weak core noIsolated (by omega) m (mem_middle.mp hm) only before.1)
    have over : b < (maxima Q).card := by
      by_contra! little
      have tight : b = (maxima Q).card := by omega
      exact contradiction_of_separation
        (two_maxima_separated_of_weakDeletion_retract_one_middle_tight diagram weak allReach core
          (tight ▸ after) m (mem_middle.mp hm) only)
    omega
  · by_cases two : (middle Q).card ≤ 2
    · obtain ⟨i, im, j, jm, ij⟩ := Finset.one_lt_card.mp (by omega : 1 < (middle Q).card)
      have notTwoMin : 3 ≤ (minima Q).card := by
        by_contra! few
        exact contradiction_of_separation (two_maxima_separated_of_weakDeletion_retract_two_middle
          diagram weak core noIsolated (by omega) two (mem_middle.mp im) (mem_middle.mp jm) ij)
      by_cases threeMin : (minima Q).card = 3
      · have over : b < (maxima Q).card := by
          by_contra! little
          have tight : b = (maxima Q).card := by omega
          exact contradiction_of_separation
            (two_maxima_separated_of_weakDeletion_retract_three_minima_two_middle
              diagram weak core threeMin.le two noIsolated (tight ▸ after)
              (mem_middle.mp im) (mem_middle.mp jm) ij)
        omega
      · omega
    · by_cases twoMin : (minima Q).card = 2
      · by_cases threeMiddle : (middle Q).card = 3
        · have over : b < (maxima Q).card := by
            by_contra! little
            have tight : b = (maxima Q).card := by omega
            exact contradiction_of_separation
              (two_maxima_separated_of_weakDeletion_retract_two_minima_three_middle
                diagram weak core noIsolated twoMin.le threeMiddle.le (tight ▸ after))
          omega
        · omega
      · omega

end FiniteTopology
