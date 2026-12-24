module

public import ThirteenOneBeatTargetDispositions
public import FiniteTopologyR865ShallowEightOneBeatExistingFirstBarriers
public import FiniteTopologyR865ShallowEightOneBeatEndpointFloors00
public import FiniteTopologyR865ShallowEightOneBeatEndpointFloors01
public import FiniteTopologyR865ShallowEightOneBeatEndpointFloors02
public import FiniteTopologyR865ShallowEightOneBeatEndpointFloors03
public import FiniteTopologyR865ShallowEightOneBeatEndpointFloors04
public import FiniteTopologyR865ShallowEightOneBeatEndpointFloors05
public import ThirteenShallowEightSevenOrdinaryLower

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight

open FiniteTopology Topology FiniteTopology.WeakTwoBlockDrop
open ThirteenNoBeatLayout.OneBeatCore
open FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight
open ThirteenShallowEightSeven (ordinary_lower_of_cycle_bank beatDeleteProfile )

set_option maxHeartbeats 0
set_option maxRecDepth 32000


theorem one_beat_model_floor_or_target_deep {r : Rows} (known : r ∈ ruledModels)
    (order : StrictOrder 13 r) {b j : Nat} (actual : HasAtlasProfile (ofRows order 12) 8 1 b j) :
    5 ≤ b ∨ 1 < j := by
  obtain prior | last := List.mem_append.mp known
  · obtain realized | ordinary := List.mem_append.mp prior
    · obtain ⟨other,profile,_,_⟩ := ThirteenNoBeatLayout.OneBeatCore.each_row_realized realized
      have same : other = order := Subsingleton.elim _ _
      exact Or.inl (ordinary_floor_from_existing_profile _ (by decide) (same ▸ profile) actual)
    · simp only [ordinaryRejectedRows,List.mem_cons,List.not_mem_nil,or_false] at ordinary
      rcases ordinary with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (EndpointFloorQ00.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ01.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ02.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ03.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ04.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ05.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ06.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ07.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ08.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ09.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ10.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ11.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ12.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ13.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ14.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ15.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ16.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ17.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ18.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ19.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ20.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ21.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ22.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ23.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ24.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ25.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ26.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ27.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ28.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ29.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ30.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ31.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ32.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ33.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ34.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ35.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ36.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ37.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ38.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ39.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ40.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ41.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ42.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ43.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ44.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ45.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ46.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ47.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ48.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ49.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ50.actual_ordinary_floor order actual)
      · exact Or.inl (EndpointFloorQ51.actual_ordinary_floor order actual)
  · simp only [ThirteenShallowEightSeven.excludedRows,List.mem_cons,List.not_mem_nil,or_false] at last
    rcases last with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (ExistingFirstBarrierN12I14.target_requires_depth_more_than_one order actual)
    · exact Or.inr (ExistingFirstBarrierN12I15.target_requires_depth_more_than_one order actual)
    · exact Or.inr (ExistingFirstBarrierN12I16.target_requires_depth_more_than_one order actual)
    · exact Or.inr (ExistingFirstBarrierN12I17.target_requires_depth_more_than_one order actual)
    · exact Or.inr (ExistingFirstBarrierN12I34.target_requires_depth_more_than_one order actual)
    · exact Or.inr (ExistingFirstBarrierN12I39.target_requires_depth_more_than_one order actual)
    · exact Or.inr (ExistingFirstBarrierN12I43.target_requires_depth_more_than_one order actual)
    · exact Or.inr (ExistingFirstBarrierN12I48.target_requires_depth_more_than_one order actual)
    · exact Or.inr (ExistingFirstBarrierN13I23.target_requires_depth_more_than_one order actual)
    · exact Or.inr (ExistingFirstBarrierN13I32.target_requires_depth_more_than_one order actual)
    · exact Or.inr (ExistingFirstBarrierN13I42.target_requires_depth_more_than_one order actual)
    · exact Or.inr (ExistingFirstBarrierN13I53.target_requires_depth_more_than_one order actual)
    · exact Or.inr (ExistingFirstBarrierN13I62.target_requires_depth_more_than_one order actual)

#print axioms one_beat_model_floor_or_target_deep

end FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight
