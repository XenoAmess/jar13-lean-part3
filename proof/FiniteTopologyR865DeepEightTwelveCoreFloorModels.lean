module

public import FiniteTopologyR865DeepEightTwelveCoreFloorCompareSurvivorOrdinary
public import ThirteenOneBeatTargetDispositions
public import FiniteTopologyR865DeepEightTwelveCoreFloorFromFirstBarriers
public import FiniteTopologyR865DeepEightTwelveCoreFloorFromCycleBanks00
public import FiniteTopologyR865DeepEightTwelveCoreFloorFromCycleBanks01
public import FiniteTopologyR865DeepEightTwelveCoreFloorFromCycleBanks02
public import FiniteTopologyR865DeepEightTwelveCoreFloorFromCycleBanks03
public import FiniteTopologyR865DeepEightTwelveCoreFloorFromCycleBanks04
public import FiniteTopologyR865DeepEightTwelveCoreFloorFromCycleBanks05
public import ThirteenShallowEightSevenOrdinaryLower

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight

open FiniteTopology Topology FiniteTopology.WeakTwoBlockDrop
open ThirteenNoBeatLayout.OneBeatCore
open FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight
open ThirteenShallowEightSeven (ordinary_lower_of_cycle_bank beatDeleteProfile )

set_option maxHeartbeats 0
set_option maxRecDepth 32000


theorem one_beat_model_has_ordinary_floor_five {r : Rows} (known : r ∈ ruledModels)
    (order : StrictOrder 13 r) {sourceDepth b j : Nat} (actual : HasAtlasProfile (ofRows order 12) 8 sourceDepth b j) :
    5 ≤ b := by
  obtain prior | last := List.mem_append.mp known
  · obtain realized | ordinary := List.mem_append.mp prior
    · obtain ⟨other,profile,_,_⟩ := ThirteenNoBeatLayout.OneBeatCore.each_row_realized realized
      have same : other = order := Subsingleton.elim _ _
      exact (ordinary_floor_from_same_marked_survivor _ (by decide) (same ▸ profile) actual)
    · simp only [ordinaryRejectedRows,List.mem_cons,List.not_mem_nil,or_false] at ordinary
      rcases ordinary with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (ArbitrarySourceEndpointFloorQ00.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ01.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ02.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ03.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ04.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ05.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ06.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ07.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ08.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ09.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ10.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ11.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ12.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ13.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ14.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ15.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ16.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ17.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ18.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ19.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ20.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ21.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ22.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ23.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ24.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ25.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ26.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ27.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ28.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ29.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ30.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ31.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ32.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ33.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ34.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ35.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ36.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ37.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ38.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ39.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ40.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ41.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ42.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ43.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ44.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ45.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ46.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ47.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ48.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ49.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ50.actual_ordinary_floor order actual)
      · exact (ArbitrarySourceEndpointFloorQ51.actual_ordinary_floor order actual)
  · simp only [ThirteenShallowEightSeven.excludedRows,List.mem_cons,List.not_mem_nil,or_false] at last
    rcases last with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (OrdinaryFloorOfFirstBarrierN12I14.actual_ordinary_floor order actual)
    · exact (OrdinaryFloorOfFirstBarrierN12I15.actual_ordinary_floor order actual)
    · exact (OrdinaryFloorOfFirstBarrierN12I16.actual_ordinary_floor order actual)
    · exact (OrdinaryFloorOfFirstBarrierN12I17.actual_ordinary_floor order actual)
    · exact (OrdinaryFloorOfFirstBarrierN12I34.actual_ordinary_floor order actual)
    · exact (OrdinaryFloorOfFirstBarrierN12I39.actual_ordinary_floor order actual)
    · exact (OrdinaryFloorOfFirstBarrierN12I43.actual_ordinary_floor order actual)
    · exact (OrdinaryFloorOfFirstBarrierN12I48.actual_ordinary_floor order actual)
    · exact (OrdinaryFloorOfFirstBarrierN13I23.actual_ordinary_floor order actual)
    · exact (OrdinaryFloorOfFirstBarrierN13I32.actual_ordinary_floor order actual)
    · exact (OrdinaryFloorOfFirstBarrierN13I42.actual_ordinary_floor order actual)
    · exact (OrdinaryFloorOfFirstBarrierN13I53.actual_ordinary_floor order actual)
    · exact (OrdinaryFloorOfFirstBarrierN13I62.actual_ordinary_floor order actual)

#print axioms one_beat_model_has_ordinary_floor_five

end FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight
