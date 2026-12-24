module

public import FiniteTopology
public import FiniteTopologyLS
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSWeakDeletionHighTargetAddSevenThreeMiddle
public import FiniteTopologyLSWeakDeletionHighTargetAntichainSmallIntersection
public import FiniteTopologyLSWeakDeletionHighTargetBoundaryShape
public import FiniteTopologyLSWeakDeletionHighTargetRetractAddFive
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyLSWeakDeletionHighTargetThreeMiddleAntichainTwoShared
public import FiniteTopologyLSWeakDeletionHighTargetThreeMiddleComparable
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

/-- Every strict ordinary increase to category b ≥ 2 under deletion of a weak point
from a connected finite poset needs at least b+8 source points. -/
theorem connected_card_ge_targetOrdinary_add_eight_of_weakDeletion_rise
    {P : Type u} [PartialOrder P] [Finite P] {x : P} (weak : IsWeakPoint x)
    (connected : orderComponentCount P = 1) {a b : Nat} (bLow : 2 ≤ b)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet {y : P // y ≠ x}) b) (rise : a < b) :
    b + 8 ≤ Nat.card P := by
  classical
  by_contra! small
  let Q := {y : P // y ≠ x}
  letI : Fintype Q := Fintype.ofFinite Q
  let diagram : WeakDeletionOrderRetract x Q := WeakDeletionOrderRetract.identity x
  obtain ⟨core, threeMin, threeMid, tight⟩ := target_layer_shape_of_weakDeletion_rise_add_seven_three_middle
    weak connected bLow (by omega) before after rise
  change (maxima Q).card = b at tight
  obtain ⟨q, path⟩ := diagram.exists_reach weak connected
  have minSize := connected_ordinary_add_two_le_card Q q path bLow after
  letI : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have noIsolated := not_isolated_of_connected q path
  have ordinary : HasOrdinaryCategory (WithLowerSet Q) (maxima Q).card := tight.symm ▸ after
  by_cases comparable : ∃ i j : Q, IsMiddle i ∧ IsMiddle j ∧ i < j
  · obtain ⟨i, j, im, jm, ij⟩ := comparable
    have budget := maxima_card_le_sourceOrdinary_of_weakDeletion_three_middle_comparable_tight
      diagram weak core noIsolated threeMin.le threeMid.le im jm ij ordinary before.1
    omega
  · have anti {i j : Q} (im : IsMiddle i) (jm : IsMiddle j) (ij : i < j) : False :=
      comparable ⟨i, j, im, jm, ij⟩
    have separates {v w : Q} (vm : IsMax v) (wm : IsMax w) (vw : v ≠ w)
        {U : Set (WithLowerSet P)} (hv : WithLowerSet.toLowerSet (diagram.toSource v) ∈ U)
        (hw : WithLowerSet.toLowerSet (diagram.toSource w) ∈ U) : ¬ IsCategoricalOpen U := by
      by_cases twoShared : ∃ i j : Q, IsMiddle i ∧ IsMiddle j ∧ i ≠ j ∧
          i < v ∧ i < w ∧ j < v ∧ j < w
      · obtain ⟨i, j, im, jm, ij, iv, iw, jv, jw⟩ := twoShared
        exact two_maxima_separated_of_shared_middle_antichain_pair diagram weak core threeMin.le anti
          ordinary vm wm vw im jm ij iv iw jv jw hv hw
      · have only {i j : Q} (im : IsMiddle i) (iv : i < v) (iw : i < w) (jm : IsMiddle j)
            (jv : j < v) (jw : j < w) : i = j :=
          Classical.byContradiction (fun ne => twoShared ⟨i, j, im, jm, ne, iv, iw, jv, jw⟩)
        exact two_maxima_separated_of_weakDeletion_three_middle_at_most_one_shared diagram weak core
          noIsolated threeMin.le threeMid.le anti ordinary vm wm vw (fun {_ _} => only) hv hw
    have budget := maxima_card_le_of_separating_weakDeletion_charts diagram
      (fun {_ _} => separates) before.1
    omega

end FiniteTopology

#print axioms FiniteTopology.connected_card_ge_targetOrdinary_add_eight_of_weakDeletion_rise
