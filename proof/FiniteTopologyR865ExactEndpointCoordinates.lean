module

public import FiniteTopologyR865EndpointTable
public import FiniteTopologyR865EndpointSourceCoordinates
public import FiniteTopologyR865EndpointNoHighTargetRise
public import FiniteTopologyR865OriginalDepthTwoTightNormalForm
public import FiniteTopologyModernWeakInsertionBoundary
public import FiniteTopologyLSWeakTwoDepthBoundThrough13Modern
import all FiniteTopologyModernSharpDropProof

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum

open Topology

theorem target_ordinary_le_nine_of_realized {a i b j : Nat}
    (actual : ConnectedWeakTwoNonDiagonalProfileAt 13 a i b j) :
    b ≤ 9 := by
  by_contra! large
  have before := source_ordinary_le_nine_of_realized actual
  exact not_realized_rise_high_target (by omega) (by omega) actual

/-- At the ordinary-nine depth-two size minimum the original normal form
forces the deleted point to be a beat point, hence the label could not change. -/
theorem not_realized_deep_nine_target {a i : Nat} :
    ¬ ConnectedWeakTwoNonDiagonalProfileAt 13 a i 9 2 := by
  rintro ⟨different, P, _, _, _, point, size, connected, weak, before, after⟩
  let Q := {y : P // y ≠ point}
  have reaches := (orderComponentCount_eq_one_iff_connected point).mp connected
  obtain ⟨base, paths⟩ := weakPoint_delete_connected weak reaches
  have count : Nat.card Q + 1 = Nat.card P := deletedCard_add_one point
  have exactSize : Nat.card Q = 9 + 3 := by omega
  obtain ⟨r, two, upper, ⟨label⟩⟩ :=
    connected_ordinary_add_three_orderIso_depthTwoExtremal Q base paths
      after.2.2.1 after.1 exactSize after.2.2.2.ge
  have beat := weakPoint_isBeat_of_delete_heightLEOne_noUniqueCommonNeighbor label
    DepthTwoExtremalOrder.height
    (DepthTwoExtremalOrder.noUniqueCommonStrictPredecessor 9 r)
    (DepthTwoExtremalOrder.noUniqueCommonStrictSuccessor two upper) weak
  exact changed_profile_excludes_beat before after different beat

/-- Every actual non-diagonal endpoint is among the 196 fixed R865 labels. -/
theorem realized_mem_candidateProfiles {a i b j : Nat}
    (actual : ConnectedWeakTwoNonDiagonalProfileAt 13 a i b j) :
    ((a, i), (b, j)) ∈ candidateProfiles := by
  obtain ⟨aLow, bLow, iZero, jZero⟩ := ordinary_and_zero_depth_coordinates actual
  have aHigh := source_ordinary_le_nine_of_realized actual
  have bHigh := target_ordinary_le_nine_of_realized actual
  have bounds := spectrum_coordinates_bounded_of_depth_bound
    weakTwoDepthBoundThrough13 (n := 12) (by decide) actual
  have depthSource := bounds.2.1
  have depthTarget := bounds.2.2.2
  have last : (b, j) ≠ (9, 2) := by
    intro same
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact not_realized_deep_nine_target actual
  have source : (a, i) ∈ sourceCoordinates := by
    interval_cases a <;> interval_cases i <;> simp_all [sourceCoordinates]
  have survivor : (b, j) ∈ deletionCoordinates := by
    interval_cases b <;> interval_cases j <;> simp_all [deletionCoordinates]
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨source, survivor⟩, actual.1⟩

#print axioms target_ordinary_le_nine_of_realized
#print axioms not_realized_deep_nine_target
#print axioms realized_mem_candidateProfiles

end FiniteTopology.MarkedOrder.R865EndpointSpectrum
