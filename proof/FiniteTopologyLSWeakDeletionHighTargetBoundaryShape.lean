module

public import FiniteTopology
public import FiniteTopologyLS
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSWeakDeletionHeightOneBeatCore
public import FiniteTopologyLSWeakDeletionHighTargetAddFour
public import FiniteTopologyLSWeakDeletionHighTargetRetractBoundary
public import FiniteTopologyLSWeakDeletionHighTargetRetractMiddle
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyLSWeakDeletionHighTargetThreeMiddle
public import FiniteTopologyLSWeakDeletionOrdinaryExtremal
public import FiniteTopologyObstructionStructure
public import FiniteTopologyOrderComponents
public import FiniteTopologySharpRiseElementary
public import FiniteTopologySmallLSComponents
public import FiniteTopologyStructure
public import FiniteTopologyWeakDeletionComponentEquivalence
public import FiniteTopologyWeakPointGraph
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u v

theorem maxima_card_le_of_separating_weakDeletion_charts
    {P : Type u} [PartialOrder P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C] (diagram : WeakDeletionOrderRetract x C)
    (separation : ∀ {u v : C}, IsMax u → IsMax v → u ≠ v →
        ∀ {U : Set (WithLowerSet P)}, WithLowerSet.toLowerSet (diagram.toSource u) ∈ U →
          WithLowerSet.toLowerSet (diagram.toSource v) ∈ U → ¬ IsCategoricalOpen U)
    {a : Nat} (before : HasCategoricalOpenCover (WithLowerSet P) a) :
    (maxima C).card ≤ a := by
  classical
  obtain ⟨opens, categorical, covers⟩ := before
  choose chart includes using fun y : maxima C =>
    covers (WithLowerSet.toLowerSet (diagram.toSource y.val))
  have injective : Function.Injective chart := by
    intro y z equal
    apply Classical.byContradiction
    intro neq
    exact separation (mem_maxima.mp y.property) (mem_maxima.mp z.property)
      (fun eq => neq (Subtype.ext eq)) (includes y) (equal.symm ▸ includes z) (categorical (chart y))
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective chart injective

/-- A rise on b+6 source vertices requires a beat-free survivor with shape
(minima,middle,maxima) in the stated three-element list. -/
theorem target_layer_shape_of_weakDeletion_rise_add_six
    {P : Type u} [PartialOrder P] [Finite P] {x : P} (weak : IsWeakPoint x)
    (connected : orderComponentCount P = 1)
    [Fintype {y : P // y ≠ x}] {a b : Nat} (bLow : 2 ≤ b)
    (size : Nat.card P ≤ b + 6)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet {y : P // y ≠ x}) b) (rise : a < b) :
    let Q := {y : P // y ≠ x}
    NoBeat Q ∧ ((minima Q).card, (middle Q).card, (maxima Q).card) ∈
      ({(3, 1, b + 1), (4, 1, b), (3, 2, b)} : Finset (Nat × Nat × Nat)) := by
  classical
  let Q := {y : P // y ≠ x}
  have core : NoBeat Q := noBeat_target_of_weakDeletion_rise_add_six weak connected bLow size before after rise
  have minSize := connected_card_ge_targetOrdinary_add_six_of_weakDeletion_rise x weak connected bLow before after rise
  have one := deletedCard_add_one x
  change Nat.card Q + 1 = Nat.card P at one
  have Qsize : Nat.card Q = b + 5 := by omega
  have reachP := (orderComponentCount_eq_one_iff_connected x).mp connected
  have connectedQ := (orderComponentCount_delete_weakPoint x weak).trans connected
  obtain ⟨q⟩ : Nonempty Q := nonempty_delete_weakPoint x weak
  have reachQ := (orderComponentCount_eq_one_iff_connected q).mp connectedQ
  letI : Nonempty Q := ⟨q⟩
  letI : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have noIsolated := not_isolated_of_connected q reachQ
  have minCount := minima_card_ge_two core noIsolated
  have maxCount : b ≤ (maxima Q).card := Nat.le_of_not_gt
    fun less => after.2 _ less (hasCategoricalOpenCover_maxima Q)
  have total := ObstructionStructure.level_card_sum noIsolated
  rw [← Nat.card_eq_fintype_card, Qsize] at total
  have pos : 0 < (middle Q).card := by
    apply Nat.pos_of_ne_zero
    intro none
    have height : HeightLEOne Q := fun {_ v _} uv vw => by
      have mid : v ∈ middle Q :=
        mem_middle.mpr ⟨fun minimum => minimum.not_lt uv, fun maximum => maximum.not_lt vw⟩
      rw [Finset.card_eq_zero.mp none] at mid
      simp at mid
    exact (not_le.mpr rise) (ordinary_category_le_of_weakDeletion_heightLEOne_retract
      (C := Q) x weak reachP OrderHom.id OrderHom.id (fun _ => rfl) height
      ⟨ContinuousMap.HomotopyEquiv.refl _⟩ before after)
  have threeMin : 3 ≤ (minima Q).card := by
    by_contra! fewMin
    have twoMid : 1 < (middle Q).card := by
      by_contra! little
      obtain ⟨z, zm⟩ := Finset.card_pos.mp pos
      have only (y : Q) (ym : IsMiddle y) : y = z :=
        Finset.card_le_one.mp little y (mem_middle.mpr ym) z zm
      have three := (extrema_three_of_middle_singleton core (mem_middle.mp zm) only).1
      omega
    let diagram : WeakDeletionOrderRetract x Q := WeakDeletionOrderRetract.identity x
    have separated : ∀ {u v : Q}, IsMax u → IsMax v → u ≠ v →
        ∀ {U : Set (WithLowerSet P)}, WithLowerSet.toLowerSet (diagram.toSource u) ∈ U →
          WithLowerSet.toLowerSet (diagram.toSource v) ∈ U → ¬ IsCategoricalOpen U := by
      by_cases atMostTwo : (middle Q).card ≤ 2
      · obtain ⟨i, im, j, jm, ij⟩ := Finset.one_lt_card.mp twoMid
        exact two_maxima_separated_of_weakDeletion_retract_two_middle diagram weak core noIsolated
          (by omega) atMostTwo (mem_middle.mp im) (mem_middle.mp jm) ij
      · have eq : b = (maxima Q).card := by omega
        exact two_maxima_separated_of_weakDeletion_retract_two_minima_three_middle diagram weak core
          noIsolated (by omega) (by omega) (eq ▸ after)
    have required := maxima_card_le_of_separating_weakDeletion_charts diagram separated before.1
    omega
  change NoBeat Q ∧ ((minima Q).card, (middle Q).card, (maxima Q).card) ∈
    ({(3, 1, b + 1), (4, 1, b), (3, 2, b)} : Finset (Nat × Nat × Nat))
  refine ⟨core, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

end FiniteTopology
