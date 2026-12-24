module

public import FiniteTopology
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSWeakDeletionHighTargetBoundaryShape
public import FiniteTopologyLSWeakDeletionHighTargetOneMiddleThreeMinima
public import FiniteTopologyLSWeakDeletionHighTargetOneMiddleTight
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyLSWeakDeletionHighTargetThreeMinimaTwoMiddle
public import FiniteTopologyObstructionStructure
public import FiniteTopologyOrderComponents
public import FiniteTopologySharpRiseElementary
public import FiniteTopologySmallLSConnectedOrdinaryMinimum
public import FiniteTopologyStructure
public import FiniteTopologyWeakDeletionComponentEquivalence
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u

/-- An ordinary rise to category b needs at least b+7 source points. -/
theorem connected_card_ge_targetOrdinary_add_seven_of_weakDeletion_rise
    {P : Type u} [PartialOrder P] [Finite P] {x : P} (weak : IsWeakPoint x)
    (connected : orderComponentCount P = 1) {a b : Nat} (bLow : 2 ≤ b)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet {y : P // y ≠ x}) b) (rise : a < b) :
    b + 7 ≤ Nat.card P := by
  classical
  by_contra! small
  let Q := {y : P // y ≠ x}
  letI : Fintype Q := Fintype.ofFinite Q
  obtain ⟨core, shape⟩ := target_layer_shape_of_weakDeletion_rise_add_six_three_minima
    weak connected bLow (by omega) before after rise
  change ((minima Q).card, (middle Q).card, (maxima Q).card) ∈
      ({(3, 1, b + 1), (3, 2, b)} : Finset (Nat × Nat × Nat)) at shape
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at shape
  have connectedQ : orderComponentCount Q = 1 :=
    (orderComponentCount_delete_weakPoint x weak).trans connected
  obtain ⟨q⟩ : Nonempty Q := nonempty_delete_weakPoint x weak
  have reachQ := (orderComponentCount_eq_one_iff_connected q).mp connectedQ
  have low := connected_ordinary_add_two_le_card Q q reachQ bLow after
  letI : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have noIsolated := not_isolated_of_connected q reachQ
  let diagram : WeakDeletionOrderRetract x Q := WeakDeletionOrderRetract.identity x
  rcases shape with ⟨three, one, _⟩ | ⟨three, two, tight⟩
  · obtain ⟨m, hm⟩ := Finset.card_pos.mp (by omega : 0 < (middle Q).card)
    have only (y : Q) (ym : IsMiddle y) : y = m :=
      Finset.card_le_one.mp (by omega) y (mem_middle.mpr ym) m hm
    exact after.2 _ rise (hasCategoricalOpenCover_of_weakDeletion_retract_one_middle_three_minima
      diagram weak core noIsolated three.le m (mem_middle.mp hm) only before.1)
  · obtain ⟨i, im, j, jm, ij⟩ := Finset.one_lt_card.mp (by omega : 1 < (middle Q).card)
    have bound := maxima_card_le_of_separating_weakDeletion_charts diagram
      (two_maxima_separated_of_weakDeletion_retract_three_minima_two_middle diagram weak core
        three.le two.le noIsolated (tight.symm ▸ after) (mem_middle.mp im) (mem_middle.mp jm) ij) before.1
    omega

end FiniteTopology
