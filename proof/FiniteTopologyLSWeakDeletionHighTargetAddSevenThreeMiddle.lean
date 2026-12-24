module

public import FiniteTopology
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSWeakDeletionHighTargetAddSevenTwoShapes
public import FiniteTopologyLSWeakDeletionHighTargetFourMiddleTight
public import FiniteTopologyLSWeakDeletionHighTargetRetractAddFive
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyObstructionStructure
public import FiniteTopologyOrderComponents
public import FiniteTopologySharpRiseElementary
public import FiniteTopologySmallLSConnectedOrdinaryMinimum
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u

/-- With b+7 source points a strict rise to b ≥ 2 requires a beat-free
survivor with three minima, three middle points, and b maxima. -/
theorem target_layer_shape_of_weakDeletion_rise_add_seven_three_middle
    {P : Type u} [PartialOrder P] [Finite P] {x : P} (weak : IsWeakPoint x)
    (connected : orderComponentCount P = 1)
    [Fintype {y : P // y ≠ x}] {a b : Nat} (bLow : 2 ≤ b)
    (size : Nat.card P ≤ b + 7)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet {y : P // y ≠ x}) b) (rise : a < b) :
    let Q := {y : P // y ≠ x}
    NoBeat Q ∧ (minima Q).card = 3 ∧ (middle Q).card = 3 ∧ (maxima Q).card = b := by
  classical
  let Q := {y : P // y ≠ x}
  let diagram : WeakDeletionOrderRetract x Q := WeakDeletionOrderRetract.identity x
  obtain ⟨core, shapes⟩ := target_layer_shape_of_weakDeletion_rise_add_seven_two_shapes
    weak connected bLow size before after rise
  change ((minima Q).card, (middle Q).card, (maxima Q).card) ∈
    ({(2, 4, b), (3, 3, b)} : Finset (Nat × Nat × Nat)) at shapes
  change NoBeat Q ∧ (minima Q).card = 3 ∧ (middle Q).card = 3 ∧ (maxima Q).card = b
  refine ⟨core, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at shapes
  obtain ⟨q, reachQ⟩ := diagram.exists_reach weak connected
  have low := connected_ordinary_add_two_le_card Q q reachQ bLow after
  letI : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have noIsolated := not_isolated_of_connected q reachQ
  rcases shapes with ⟨two, four, tight⟩ | remaining
  · have lower := maxima_card_le_sourceOrdinary_of_weakDeletion_two_minima_four_middle_tight
      diagram weak core noIsolated two.le four.le (tight.symm ▸ after) before.1
    omega
  · exact remaining

end FiniteTopology
