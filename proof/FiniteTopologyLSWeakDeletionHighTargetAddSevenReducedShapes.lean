module

public import FiniteTopology
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSWeakDeletionHighTargetAddSevenShape
public import FiniteTopologyLSWeakDeletionHighTargetOneMiddleForest
public import FiniteTopologyLSWeakDeletionHighTargetRetractAddFive
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyLSWeakDeletionHighTargetTwoMinimaThreeMiddle
public import FiniteTopologyObstructionStructure
public import FiniteTopologyOrderComponents
public import FiniteTopologySharpRiseElementary
public import FiniteTopologySmallLSConnectedOrdinaryMinimum
public import FiniteTopologyStructure
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u

/-- A rise on b+7 points has a beat-free target with one of four shapes.
The statement does not require the source to have weak category two. -/
theorem target_layer_shape_of_weakDeletion_rise_add_seven_reduced
    {P : Type u} [PartialOrder P] [Finite P] {x : P} (weak : IsWeakPoint x)
    (connected : orderComponentCount P = 1)
    [Fintype {y : P // y ≠ x}] {a b : Nat} (bLow : 2 ≤ b)
    (size : Nat.card P ≤ b + 7)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet {y : P // y ≠ x}) b) (rise : a < b) :
    let Q := {y : P // y ≠ x}
    NoBeat Q ∧ ((minima Q).card, (middle Q).card, (maxima Q).card) ∈
      ({(2, 4, b), (3, 2, b + 1), (3, 3, b), (4, 2, b)} : Finset (Nat × Nat × Nat)) := by
  classical
  let Q := {y : P // y ≠ x}
  let diagram : WeakDeletionOrderRetract x Q := WeakDeletionOrderRetract.identity x
  obtain ⟨core, shapes⟩ := target_layer_shape_of_weakDeletion_rise_add_seven
    weak connected bLow size before after rise
  change ((minima Q).card, (middle Q).card, (maxima Q).card) ∈
    ({(4, 1, b + 1), (2, 3, b + 1), (2, 4, b), (3, 2, b + 1),
      (3, 3, b), (4, 2, b)} : Finset (Nat × Nat × Nat)) at shapes
  change NoBeat Q ∧ ((minima Q).card, (middle Q).card, (maxima Q).card) ∈
    ({(2, 4, b), (3, 2, b + 1), (3, 3, b), (4, 2, b)} : Finset (Nat × Nat × Nat))
  refine ⟨core, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at shapes ⊢
  obtain ⟨q, reachQ⟩ := diagram.exists_reach weak connected
  have low := connected_ordinary_add_two_le_card Q q reachQ bLow after
  letI : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have noIsolated := not_isolated_of_connected q reachQ
  rcases shapes with ⟨_, one, _⟩ | ⟨two, three, _⟩ | rest
  · obtain ⟨m, hm⟩ := Finset.card_pos.mp (by omega : 0 < (middle Q).card)
    have only (y : Q) (ym : IsMiddle y) : y = m :=
      Finset.card_le_one.mp one.le y (mem_middle.mpr ym) m hm
    exact (after.2 _ rise
      (diagram.hasCategoricalOpenCover_of_unique_middle weak q reachQ m only before.1)).elim
  · exact (after.2 _ rise
      (diagram.hasCategoricalOpenCover_of_two_minima_three_middle weak core noIsolated
        two.le three.le q before.1)).elim
  · exact rest

end FiniteTopology
