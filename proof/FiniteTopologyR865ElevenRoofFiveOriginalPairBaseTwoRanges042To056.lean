module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRoutedRange
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00407To00409
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00409To00411
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00411To00413
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00413To00455
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00455To00457
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00457
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00458
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00459
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00460
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00461
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00462
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00463To00465
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00465To00467
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00467To00469

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def Ranges042To056 : List RoutedRange := [
  ⟨PairBaseTwoLookupAt00407To00409.part, PairBaseTwoLookupAt00407To00409.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00407To00409.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00409To00411.part, PairBaseTwoLookupAt00409To00411.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00409To00411.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00411To00413.part, PairBaseTwoLookupAt00411To00413.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00411To00413.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00413To00455.part, PairBaseTwoLookupAt00413To00455.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00413To00455.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00455To00457.part, PairBaseTwoLookupAt00455To00457.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00455To00457.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00457.part, PairBaseTwoLookupKey00457.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00457.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00458.part, PairBaseTwoLookupKey00458.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00458.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00459.part, PairBaseTwoLookupKey00459.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00459.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00460.part, PairBaseTwoLookupKey00460.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00460.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00461.part, PairBaseTwoLookupKey00461.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00461.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00462.part, PairBaseTwoLookupKey00462.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00462.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00463To00465.part, PairBaseTwoLookupAt00463To00465.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00463To00465.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00465To00467.part, PairBaseTwoLookupAt00465To00467.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00465To00467.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00467To00469.part, PairBaseTwoLookupAt00467To00469.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00467To00469.indexed_routes⟩]

theorem Ranges042To056_count : (Ranges042To056.flatMap (fun entry => entry.part.targets)).length = 4804 := by
  simp only [Ranges042To056, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil, PairBaseTwoLookupAt00407To00409.target_count, PairBaseTwoLookupAt00409To00411.target_count, PairBaseTwoLookupAt00411To00413.target_count, PairBaseTwoLookupAt00413To00455.target_count, PairBaseTwoLookupAt00455To00457.target_count, PairBaseTwoLookupKey00457.target_count, PairBaseTwoLookupKey00458.target_count, PairBaseTwoLookupKey00459.target_count, PairBaseTwoLookupKey00460.target_count, PairBaseTwoLookupKey00461.target_count, PairBaseTwoLookupKey00462.target_count, PairBaseTwoLookupAt00463To00465.target_count, PairBaseTwoLookupAt00465To00467.target_count, PairBaseTwoLookupAt00467To00469.target_count]

#print axioms Ranges042To056_count

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
