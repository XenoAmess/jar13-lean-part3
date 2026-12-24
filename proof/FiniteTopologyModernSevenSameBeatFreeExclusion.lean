module

public import FiniteTopologyModernSevenSameMinimalCoordinates
public import FiniteTopologyDeepEightBeatFreeNormalForm
public import FiniteTopologyModernSevenSameCover00
public import FiniteTopologyModernSevenSameCover01
public import FiniteTopologyModernSevenSameCover02
public import FiniteTopologyModernSevenSameCover03
public import FiniteTopologyModernSevenSameCover04
public import FiniteTopologyModernSevenSameCover05
public import FiniteTopologyModernSevenSameCover06
public import FiniteTopologyModernSevenSameCover07
public import FiniteTopologyModernSevenSameCover08
public import FiniteTopologyModernSevenSameCover09
public import FiniteTopologyModernSevenSameCover10
public import FiniteTopologyModernSevenSameCover11
public import FiniteTopologyModernSevenSameCover12
public import FiniteTopologyModernSevenSameCover13
public import FiniteTopologyModernSevenSameCover14
public import FiniteTopologyModernSevenSameCover15
public import FiniteTopologyModernSevenSameCover16
public import FiniteTopologyModernSevenSameCover17

@[expose] public section

set_option maxRecDepth 26000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySevenSameMinimal

open Topology ObstructionStructure

def frameRows : List Rows :=
  (List.finRange 2).flatMap fun a => (List.finRange 2).flatMap fun b =>
    ((maskMultisets peakMasks 6 0).filter fun tail => tail.contains 2055 && tail.contains 2059).map
      (fullRows a b)

def modelRows : Fin 18 → Rows := ![C00.rows, C01.rows, C02.rows, C03.rows, C04.rows, C05.rows, C06.rows, C07.rows, C08.rows, C09.rows, C10.rows, C11.rows, C12.rows, C13.rows, C14.rows, C15.rows, C16.rows, C17.rows]

private theorem coverModel (index : Fin 18) (ord : StrictOrder 12 (modelRows index)) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
  fin_cases index
  · exact C00.covers ord
  · exact C01.covers ord
  · exact C02.covers ord
  · exact C03.covers ord
  · exact C04.covers ord
  · exact C05.covers ord
  · exact C06.covers ord
  · exact C07.covers ord
  · exact C08.covers ord
  · exact C09.covers ord
  · exact C10.covers ord
  · exact C11.covers ord
  · exact C12.covers ord
  · exact C13.covers ord
  · exact C14.covers ord
  · exact C15.covers ord
  · exact C16.covers ord
  · exact C17.covers ord

private structure Route where
  row : Rows
  index : Fin 18
  labels : Fin 12 → Fin 12

private def routes : List Route := [
  ⟨[2044, 2032, 528, 1040, 0, 0, 0, 0, 0, 0, 0, 1564],0,![11, 10, 7, 8, 0, 3, 4, 5, 6, 1, 2, 9]⟩,
  ⟨[2044, 2032, 784, 1040, 0, 0, 0, 0, 0, 0, 0, 1820],2,![11, 10, 8, 7, 0, 4, 5, 6, 2, 3, 1, 9]⟩,
  ⟨[2044, 2032, 272, 1552, 0, 0, 0, 0, 0, 0, 0, 1820],2,![11, 10, 7, 8, 0, 4, 5, 6, 1, 2, 3, 9]⟩,
  ⟨[2044, 2032, 912, 1040, 0, 0, 0, 0, 0, 0, 0, 1948],4,![11, 10, 8, 7, 0, 5, 6, 2, 3, 4, 1, 9]⟩,
  ⟨[2044, 2032, 400, 1552, 0, 0, 0, 0, 0, 0, 0, 1948],9,![11, 9, 7, 8, 0, 5, 6, 1, 2, 3, 4, 10]⟩,
  ⟨[2044, 2032, 144, 1808, 0, 0, 0, 0, 0, 0, 0, 1948],4,![11, 10, 7, 8, 0, 5, 6, 1, 2, 3, 4, 9]⟩,
  ⟨[2044, 2032, 976, 1040, 0, 0, 0, 0, 0, 0, 0, 2012],6,![11, 9, 8, 7, 0, 6, 2, 3, 4, 5, 1, 10]⟩,
  ⟨[2044, 2032, 464, 1552, 0, 0, 0, 0, 0, 0, 0, 2012],11,![11, 9, 8, 7, 0, 6, 3, 4, 5, 1, 2, 10]⟩,
  ⟨[2044, 2032, 208, 1808, 0, 0, 0, 0, 0, 0, 0, 2012],11,![11, 9, 7, 8, 0, 6, 1, 2, 3, 4, 5, 10]⟩,
  ⟨[2044, 2032, 80, 1936, 0, 0, 0, 0, 0, 0, 0, 2012],6,![11, 9, 7, 8, 0, 6, 1, 2, 3, 4, 5, 10]⟩,
  ⟨[2044, 2032, 1008, 1040, 0, 0, 0, 0, 0, 0, 0, 2044],7,![10, 9, 8, 7, 0, 2, 3, 4, 5, 6, 1, 11]⟩,
  ⟨[2044, 2032, 496, 1552, 0, 0, 0, 0, 0, 0, 0, 2044],12,![10, 9, 8, 7, 0, 3, 4, 5, 6, 1, 2, 11]⟩,
  ⟨[2044, 2032, 240, 1808, 0, 0, 0, 0, 0, 0, 0, 2044],14,![10, 9, 7, 8, 0, 1, 2, 3, 4, 5, 6, 11]⟩,
  ⟨[2044, 2032, 112, 1936, 0, 0, 0, 0, 0, 0, 0, 2044],12,![10, 9, 7, 8, 0, 1, 2, 3, 4, 5, 6, 11]⟩,
  ⟨[2044, 2032, 48, 2000, 0, 0, 0, 0, 0, 0, 0, 2044],7,![10, 9, 7, 8, 0, 1, 2, 3, 4, 5, 6, 11]⟩,
  ⟨[2036, 2040, 528, 1040, 0, 0, 0, 0, 0, 0, 0, 1564],1,![10, 11, 7, 8, 0, 3, 4, 5, 6, 1, 2, 9]⟩,
  ⟨[2036, 2040, 784, 1040, 0, 0, 0, 0, 0, 0, 0, 1820],3,![11, 10, 8, 7, 0, 4, 5, 6, 2, 3, 1, 9]⟩,
  ⟨[2036, 2040, 272, 1552, 0, 0, 0, 0, 0, 0, 0, 1820],3,![10, 11, 7, 8, 0, 4, 5, 6, 1, 2, 3, 9]⟩,
  ⟨[2036, 2040, 912, 1040, 0, 0, 0, 0, 0, 0, 0, 1948],5,![11, 10, 8, 7, 0, 5, 6, 2, 3, 4, 1, 9]⟩,
  ⟨[2036, 2040, 400, 1552, 0, 0, 0, 0, 0, 0, 0, 1948],10,![10, 11, 7, 8, 0, 5, 6, 1, 2, 3, 4, 9]⟩,
  ⟨[2036, 2040, 144, 1808, 0, 0, 0, 0, 0, 0, 0, 1948],5,![10, 11, 7, 8, 0, 5, 6, 1, 2, 3, 4, 9]⟩,
  ⟨[2036, 2040, 976, 1040, 0, 0, 0, 0, 0, 0, 0, 2012],16,![11, 10, 8, 7, 0, 6, 1, 2, 3, 4, 5, 9]⟩,
  ⟨[2036, 2040, 464, 1552, 0, 0, 0, 0, 0, 0, 0, 2012],17,![11, 10, 8, 7, 0, 6, 1, 2, 3, 4, 5, 9]⟩,
  ⟨[2036, 2040, 208, 1808, 0, 0, 0, 0, 0, 0, 0, 2012],17,![10, 11, 7, 8, 0, 6, 4, 5, 1, 2, 3, 9]⟩,
  ⟨[2036, 2040, 80, 1936, 0, 0, 0, 0, 0, 0, 0, 2012],16,![10, 11, 7, 8, 0, 6, 5, 1, 2, 3, 4, 9]⟩,
  ⟨[2036, 2040, 1008, 1040, 0, 0, 0, 0, 0, 0, 0, 2044],8,![10, 9, 8, 7, 0, 2, 3, 4, 5, 6, 1, 11]⟩,
  ⟨[2036, 2040, 496, 1552, 0, 0, 0, 0, 0, 0, 0, 2044],13,![10, 9, 8, 7, 0, 3, 4, 5, 6, 1, 2, 11]⟩,
  ⟨[2036, 2040, 240, 1808, 0, 0, 0, 0, 0, 0, 0, 2044],15,![9, 10, 7, 8, 0, 1, 2, 3, 4, 5, 6, 11]⟩,
  ⟨[2036, 2040, 112, 1936, 0, 0, 0, 0, 0, 0, 0, 2044],13,![9, 10, 7, 8, 0, 1, 2, 3, 4, 5, 6, 11]⟩,
  ⟨[2036, 2040, 48, 2000, 0, 0, 0, 0, 0, 0, 0, 2044],8,![9, 10, 7, 8, 0, 1, 2, 3, 4, 5, 6, 11]⟩,
  ⟨[2040, 2036, 528, 1040, 0, 0, 0, 0, 0, 0, 0, 1564],1,![10, 11, 8, 7, 0, 3, 4, 5, 6, 2, 1, 9]⟩,
  ⟨[2040, 2036, 784, 1040, 0, 0, 0, 0, 0, 0, 0, 1820],3,![10, 11, 8, 7, 0, 4, 5, 6, 2, 3, 1, 9]⟩,
  ⟨[2040, 2036, 272, 1552, 0, 0, 0, 0, 0, 0, 0, 1820],3,![11, 10, 7, 8, 0, 4, 5, 6, 1, 2, 3, 9]⟩,
  ⟨[2040, 2036, 912, 1040, 0, 0, 0, 0, 0, 0, 0, 1948],5,![10, 11, 8, 7, 0, 5, 6, 2, 3, 4, 1, 9]⟩,
  ⟨[2040, 2036, 400, 1552, 0, 0, 0, 0, 0, 0, 0, 1948],10,![10, 11, 8, 7, 0, 5, 6, 3, 4, 1, 2, 9]⟩,
  ⟨[2040, 2036, 144, 1808, 0, 0, 0, 0, 0, 0, 0, 1948],5,![11, 10, 7, 8, 0, 5, 6, 1, 2, 3, 4, 9]⟩,
  ⟨[2040, 2036, 976, 1040, 0, 0, 0, 0, 0, 0, 0, 2012],16,![10, 11, 8, 7, 0, 6, 1, 2, 3, 4, 5, 9]⟩,
  ⟨[2040, 2036, 464, 1552, 0, 0, 0, 0, 0, 0, 0, 2012],17,![10, 11, 8, 7, 0, 6, 1, 2, 3, 4, 5, 9]⟩,
  ⟨[2040, 2036, 208, 1808, 0, 0, 0, 0, 0, 0, 0, 2012],17,![11, 10, 7, 8, 0, 6, 4, 5, 1, 2, 3, 9]⟩,
  ⟨[2040, 2036, 80, 1936, 0, 0, 0, 0, 0, 0, 0, 2012],16,![11, 10, 7, 8, 0, 6, 5, 1, 2, 3, 4, 9]⟩,
  ⟨[2040, 2036, 1008, 1040, 0, 0, 0, 0, 0, 0, 0, 2044],8,![9, 10, 8, 7, 0, 2, 3, 4, 5, 6, 1, 11]⟩,
  ⟨[2040, 2036, 496, 1552, 0, 0, 0, 0, 0, 0, 0, 2044],13,![9, 10, 8, 7, 0, 3, 4, 5, 6, 1, 2, 11]⟩,
  ⟨[2040, 2036, 240, 1808, 0, 0, 0, 0, 0, 0, 0, 2044],15,![9, 10, 8, 7, 0, 4, 5, 6, 1, 2, 3, 11]⟩,
  ⟨[2040, 2036, 112, 1936, 0, 0, 0, 0, 0, 0, 0, 2044],13,![10, 9, 7, 8, 0, 1, 2, 3, 4, 5, 6, 11]⟩,
  ⟨[2040, 2036, 48, 2000, 0, 0, 0, 0, 0, 0, 0, 2044],8,![10, 9, 7, 8, 0, 1, 2, 3, 4, 5, 6, 11]⟩,
  ⟨[2032, 2044, 528, 1040, 0, 0, 0, 0, 0, 0, 0, 1564],0,![10, 11, 7, 8, 0, 3, 4, 5, 6, 1, 2, 9]⟩,
  ⟨[2032, 2044, 784, 1040, 0, 0, 0, 0, 0, 0, 0, 1820],2,![10, 11, 8, 7, 0, 4, 5, 6, 2, 3, 1, 9]⟩,
  ⟨[2032, 2044, 272, 1552, 0, 0, 0, 0, 0, 0, 0, 1820],2,![10, 11, 7, 8, 0, 4, 5, 6, 1, 2, 3, 9]⟩,
  ⟨[2032, 2044, 912, 1040, 0, 0, 0, 0, 0, 0, 0, 1948],4,![10, 11, 8, 7, 0, 5, 6, 2, 3, 4, 1, 9]⟩,
  ⟨[2032, 2044, 400, 1552, 0, 0, 0, 0, 0, 0, 0, 1948],9,![9, 11, 7, 8, 0, 5, 6, 1, 2, 3, 4, 10]⟩,
  ⟨[2032, 2044, 144, 1808, 0, 0, 0, 0, 0, 0, 0, 1948],4,![10, 11, 7, 8, 0, 5, 6, 1, 2, 3, 4, 9]⟩,
  ⟨[2032, 2044, 976, 1040, 0, 0, 0, 0, 0, 0, 0, 2012],6,![9, 11, 8, 7, 0, 6, 2, 3, 4, 5, 1, 10]⟩,
  ⟨[2032, 2044, 464, 1552, 0, 0, 0, 0, 0, 0, 0, 2012],11,![9, 11, 8, 7, 0, 6, 3, 4, 5, 1, 2, 10]⟩,
  ⟨[2032, 2044, 208, 1808, 0, 0, 0, 0, 0, 0, 0, 2012],11,![9, 11, 7, 8, 0, 6, 1, 2, 3, 4, 5, 10]⟩,
  ⟨[2032, 2044, 80, 1936, 0, 0, 0, 0, 0, 0, 0, 2012],6,![9, 11, 7, 8, 0, 6, 1, 2, 3, 4, 5, 10]⟩,
  ⟨[2032, 2044, 1008, 1040, 0, 0, 0, 0, 0, 0, 0, 2044],7,![9, 10, 8, 7, 0, 2, 3, 4, 5, 6, 1, 11]⟩,
  ⟨[2032, 2044, 496, 1552, 0, 0, 0, 0, 0, 0, 0, 2044],12,![9, 10, 8, 7, 0, 3, 4, 5, 6, 1, 2, 11]⟩,
  ⟨[2032, 2044, 240, 1808, 0, 0, 0, 0, 0, 0, 0, 2044],14,![9, 10, 7, 8, 0, 1, 2, 3, 4, 5, 6, 11]⟩,
  ⟨[2032, 2044, 112, 1936, 0, 0, 0, 0, 0, 0, 0, 2044],12,![9, 10, 7, 8, 0, 1, 2, 3, 4, 5, 6, 11]⟩,
  ⟨[2032, 2044, 48, 2000, 0, 0, 0, 0, 0, 0, 0, 2044],7,![9, 10, 7, 8, 0, 1, 2, 3, 4, 5, 6, 11]⟩
]

private def validRoute (route : Route) : Bool :=
  orderCheck 12 (modelRows route.index) &&
    decide (Function.Injective route.labels) &&
    decide (∀ a b : Fin 12, strict route.row a b =
      strict (modelRows route.index) (route.labels a) (route.labels b))

private theorem allFrameRoutes : routes.map Route.row = frameRows := by
  decide +kernel

private theorem frameRoutes : routes.all validRoute = true := by
  decide +kernel

private theorem rows_in_atlas {a b : Fin 2} {tail : Rows}
    (valid : tail ∈ maskMultisets peakMasks 6 0) (left : 2055 ∈ tail) (right : 2059 ∈ tail) :
    fullRows a b tail ∈ frameRows := by
  apply List.mem_flatMap.mpr
  refine ⟨a,by simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨b,by simp,?_⟩
  apply List.mem_map.mpr
  refine ⟨tail,List.mem_filter.mpr ⟨valid,?_⟩,rfl⟩
  exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr left,List.contains_iff_mem.mpr right⟩

theorem frame_first_cover {row : Rows} (member : row ∈ frameRows) (order : StrictOrder 12 row) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  rw [← allFrameRoutes] at member
  obtain ⟨route,inTable,rfl⟩ := List.mem_map.mp member
  have passed := List.all_eq_true.mp frameRoutes route inTable
  simp only [validRoute, Bool.and_eq_true, decide_eq_true_eq] at passed
  obtain ⟨⟨valid, injective⟩, adequate⟩ := passed
  let model := orderCheck_sound valid
  let equiv := Equiv.ofBijective route.labels ⟨injective, Finite.surjective_of_injective injective⟩
  let iso : CategoryOrder order ≃o CategoryOrder model := ⟨equiv, by
    intro a b
    let i : Fin 12 := a
    let j : Fin 12 := b
    change (equiv i = equiv j ∨ strict (modelRows route.index) (route.labels i) (route.labels j) = true) ↔
      (i = j ∨ strict route.row i j = true)
    have comparisons : strict (modelRows route.index) (route.labels i) (route.labels j) = true ↔
        strict route.row i j = true := by rw [adequate i j]
    exact equiv.apply_eq_iff_eq.or comparisons⟩
  exact (coverModel route.index model).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr iso 1))

theorem no_same_ordinary_seven_beat_free (M : MarkedOrder.{0})
    [Fintype M.Point] [DecidableEq M.Point] (small : Nat.card M.Point ≤ 12)
    (profile : HasAtlasProfile M 7 2 7 1) (noBeat : NoBeat M.Point) : False := by
  classical
  have minimal := minimal_of_ordinary_seven_same_beat_free M small profile noBeat
  obtain ⟨size,_,_,maxima,_⟩ := ordinary_seven_beatFree_source_shape M small profile noBeat
  obtain ⟨frame⟩ := twelve_seven_minimal_frame_same_ordinary M small profile noBeat minimal
  have sees := same_ordinary_seven_hub_sees_both M small profile noBeat frame
  obtain ⟨_,_,connected,profiles⟩ := profile
  obtain ⟨a,b,tail,valid,left,right,order,iso,pin⟩ :=
    actual_coordinates size connected maxima minimal noBeat frame sees
  obtain ⟨_,before,_⟩ := profiles.holds
  have denies := firstCoverDenied_of_stable_depth_two before
  have first := frame_first_cover (rows_in_atlas valid left right) order
  exact denies (first.of_homeomorph (lowerSetHomeomorph (iteratedSubdivision_congr iso.symm 1)))

#print axioms frame_first_cover
#print axioms no_same_ordinary_seven_beat_free

end FiniteTopology.MarkedOrder.TwelveOrdinarySevenSameMinimal
