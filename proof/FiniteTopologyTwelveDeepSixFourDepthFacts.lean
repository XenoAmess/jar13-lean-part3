module

public import FiniteTopologyTwelveDeepSixFourGeometry
public import FiniteTopologyLSMarkedAtlasProfileCriterion
public import FiniteTopologyDepthConnectedTwelve
public import FiniteTopologyTwelveSevenIrreducibleEndpointTransport

@[expose] public section
namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour
open Topology ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 32000
local instance {n : Nat} {r : Rows} (o : StrictOrder n r) : Fintype (CategoryOrder o) :=
  inferInstanceAs (Fintype (Fin n))
local instance {n : Nat} {r : Rows} (o : StrictOrder n r) : DecidableEq (CategoryOrder o) :=
  inferInstanceAs (DecidableEq (Fin n))

def depth (bit : Bool) : Nat := if bit then 1 else 2

theorem actual_depth {n b : Nat} {row : Rows} (order : StrictOrder n row)
    (positive : 0 < n) (small : n ≤ 12) (connected : orderComponentCount (CategoryOrder order) = 1)
    (euler : orderEuler n row ≠ 1) (large : 2 < b)
    (ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder order)) b) {bit : Bool}
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 ↔
      bit = true) : OrderCategoryDepthAt (CategoryOrder order) 2 2 b (depth bit) := by
  cases bit with
  | true =>
    exact WeakTwoDeepStarDrops.depthOne_of_cover order positive large euler ordinary (first.mpr rfl)
  | false =>
    let P := CategoryOrder order
    let base : P := ⟨0,positive⟩
    let : Nonempty P := ⟨base⟩
    have bounded : Nat.card P ≤ 12 := by
      change Nat.card (Fin n) ≤ 12
      simpa using small
    have second := secondSubdivision_hasCategoricalOpenCover_two_of_connected_card_le_twelve
      P bounded base ((orderComponentCount_eq_one_iff_connected base).mp connected)
    apply (categoryDepthAt_two_iff_covers P b 2).mpr
    refine ⟨ordinary, ?_, second, ?_⟩
    · intro collapse
      exact euler (orderEuler_eq_one_of_binary_acyclic order positive
        (binaryAcyclic_of_weakly_contractible order collapse.1 collapse.2))
    · intro j small
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact ordinary.2 2 large
      · exact fun yes => Bool.false_ne_true (first.mp yes)

theorem target_connected : selected.all (fun p => rowConnectivityCheck 11 p.2.row) = true := by
  decide +kernel

def ExactEndpoints : Prop :=
  ∀ {p : Candidate}, p ∈ selected → ∀ (source : StrictOrder 12 p.1.row)
    (target : StrictOrder 11 p.2.row),
    HasOrdinaryCategory (WithLowerSet (CategoryOrder source)) 6 ∧
    HasOrdinaryCategory (WithLowerSet (CategoryOrder target)) 4 ∧
    p.1.Holds source ∧ p.2.Holds target

#print axioms actual_depth
#print axioms target_connected
end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour
