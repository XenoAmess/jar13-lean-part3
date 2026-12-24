module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRoutedRange
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00595
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00596To00598
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00598
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00599To00601
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00601To00604
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00604To00650
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00650To00652
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00652
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00653
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00654
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00655To00657
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00657To00659
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00659
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00660

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def Ranges070To084 : List RoutedRange := [
  ⟨PairBaseTwoLookupKey00595.part, PairBaseTwoLookupKey00595.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00595.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00596To00598.part, PairBaseTwoLookupAt00596To00598.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00596To00598.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00598.part, PairBaseTwoLookupKey00598.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00598.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00599To00601.part, PairBaseTwoLookupAt00599To00601.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00599To00601.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00601To00604.part, PairBaseTwoLookupAt00601To00604.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00601To00604.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00604To00650.part, PairBaseTwoLookupAt00604To00650.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00604To00650.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00650To00652.part, PairBaseTwoLookupAt00650To00652.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00650To00652.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00652.part, PairBaseTwoLookupKey00652.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00652.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00653.part, PairBaseTwoLookupKey00653.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00653.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00654.part, PairBaseTwoLookupKey00654.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00654.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00655To00657.part, PairBaseTwoLookupAt00655To00657.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00655To00657.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00657To00659.part, PairBaseTwoLookupAt00657To00659.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00657To00659.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00659.part, PairBaseTwoLookupKey00659.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00659.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00660.part, PairBaseTwoLookupKey00660.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00660.indexed_routes⟩]

theorem Ranges070To084_count : (Ranges070To084.flatMap (fun entry => entry.part.targets)).length = 4212 := by
  simp only [Ranges070To084, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil, PairBaseTwoLookupKey00595.target_count, PairBaseTwoLookupAt00596To00598.target_count, PairBaseTwoLookupKey00598.target_count, PairBaseTwoLookupAt00599To00601.target_count, PairBaseTwoLookupAt00601To00604.target_count, PairBaseTwoLookupAt00604To00650.target_count, PairBaseTwoLookupAt00650To00652.target_count, PairBaseTwoLookupKey00652.target_count, PairBaseTwoLookupKey00653.target_count, PairBaseTwoLookupKey00654.target_count, PairBaseTwoLookupAt00655To00657.target_count, PairBaseTwoLookupAt00657To00659.target_count, PairBaseTwoLookupKey00659.target_count, PairBaseTwoLookupKey00660.target_count]

#print axioms Ranges070To084_count

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
