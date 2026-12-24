module

public import FiniteTopology
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSWeakDeletionHighTargetAddSevenReducedShapes
public import FiniteTopologyLSWeakDeletionHighTargetBoundaryShape
public import FiniteTopologyLSWeakDeletionHighTargetRetractAddFive
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyLSWeakDeletionHighTargetThreeMinimaTwoMiddleTransfer
public import FiniteTopologyLSWeakDeletionHighTargetTwoMiddleTight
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

/-- With b+7 source points a strict rise to b ≥ 2 has a beat-free target
with either two minima and four middle points or three minima and three
middle points. In both cases it has exactly b maxima. -/
theorem target_layer_shape_of_weakDeletion_rise_add_seven_two_shapes
    {P : Type u} [PartialOrder P] [Finite P] {x : P} (weak : IsWeakPoint x)
    (connected : orderComponentCount P = 1)
    [Fintype {y : P // y ≠ x}] {a b : Nat} (bLow : 2 ≤ b)
    (size : Nat.card P ≤ b + 7)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet {y : P // y ≠ x}) b) (rise : a < b) :
    let Q := {y : P // y ≠ x}
    NoBeat Q ∧ ((minima Q).card, (middle Q).card, (maxima Q).card) ∈
      ({(2, 4, b), (3, 3, b)} : Finset (Nat × Nat × Nat)) := by
  classical
  let Q := {y : P // y ≠ x}
  let diagram : WeakDeletionOrderRetract x Q := WeakDeletionOrderRetract.identity x
  obtain ⟨core, shapes⟩ := target_layer_shape_of_weakDeletion_rise_add_seven_reduced
    weak connected bLow size before after rise
  change ((minima Q).card, (middle Q).card, (maxima Q).card) ∈
    ({(2, 4, b), (3, 2, b + 1), (3, 3, b), (4, 2, b)} : Finset (Nat × Nat × Nat)) at shapes
  change NoBeat Q ∧ ((minima Q).card, (middle Q).card, (maxima Q).card) ∈
    ({(2, 4, b), (3, 3, b)} : Finset (Nat × Nat × Nat))
  refine ⟨core, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at shapes ⊢
  obtain ⟨q, reachQ⟩ := diagram.exists_reach weak connected
  have allReach (y z : Q) : (comparabilitySetoid Q).r y z :=
    (comparabilitySetoid Q).trans (reachQ y) ((comparabilitySetoid Q).symm (reachQ z))
  have low := connected_ordinary_add_two_le_card Q q reachQ bLow after
  letI : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have noIsolated := not_isolated_of_connected q reachQ
  rcases shapes with first | ⟨three, two, _⟩ | second | ⟨_, two, tight⟩
  · exact Or.inl first
  · obtain ⟨i, im, j, jm, ij⟩ := Finset.one_lt_card.mp (by omega : 1 < (middle Q).card)
    exact (after.2 _ rise
      (diagram.hasCategoricalOpenCover_of_three_minima_two_middle weak core three.le two.le
        noIsolated (mem_middle.mp im) (mem_middle.mp jm) ij before.1)).elim
  · exact Or.inr second
  · obtain ⟨i, im, j, jm, ij⟩ := Finset.one_lt_card.mp (by omega : 1 < (middle Q).card)
    have bound := maxima_card_le_of_separating_weakDeletion_charts diagram
      (diagram.two_maxima_separated_of_two_middle_tight weak core allReach two.le
        (tight.symm ▸ after) (mem_middle.mp im) (mem_middle.mp jm) ij) before.1
    omega

end FiniteTopology
