module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRoutedRange
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00469To00471
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00471
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00472
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00473
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00474
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00475To00477
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00477To00585
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00585To00587
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00587
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00588
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00589
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00590
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00591To00593
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00593To00595

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def Ranges056To070 : List RoutedRange := [
  ⟨PairBaseTwoLookupAt00469To00471.part, PairBaseTwoLookupAt00469To00471.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00469To00471.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00471.part, PairBaseTwoLookupKey00471.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00471.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00472.part, PairBaseTwoLookupKey00472.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00472.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00473.part, PairBaseTwoLookupKey00473.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00473.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00474.part, PairBaseTwoLookupKey00474.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00474.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00475To00477.part, PairBaseTwoLookupAt00475To00477.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00475To00477.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00477To00585.part, PairBaseTwoLookupAt00477To00585.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00477To00585.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00585To00587.part, PairBaseTwoLookupAt00585To00587.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00585To00587.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00587.part, PairBaseTwoLookupKey00587.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00587.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00588.part, PairBaseTwoLookupKey00588.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00588.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00589.part, PairBaseTwoLookupKey00589.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00589.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00590.part, PairBaseTwoLookupKey00590.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00590.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00591To00593.part, PairBaseTwoLookupAt00591To00593.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00591To00593.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00593To00595.part, PairBaseTwoLookupAt00593To00595.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00593To00595.indexed_routes⟩]

theorem Ranges056To070_count : (Ranges056To070.flatMap (fun entry => entry.part.targets)).length = 3991 := by
  simp only [Ranges056To070, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil, PairBaseTwoLookupAt00469To00471.target_count, PairBaseTwoLookupKey00471.target_count, PairBaseTwoLookupKey00472.target_count, PairBaseTwoLookupKey00473.target_count, PairBaseTwoLookupKey00474.target_count, PairBaseTwoLookupAt00475To00477.target_count, PairBaseTwoLookupAt00477To00585.target_count, PairBaseTwoLookupAt00585To00587.target_count, PairBaseTwoLookupKey00587.target_count, PairBaseTwoLookupKey00588.target_count, PairBaseTwoLookupKey00589.target_count, PairBaseTwoLookupKey00590.target_count, PairBaseTwoLookupAt00591To00593.target_count, PairBaseTwoLookupAt00593To00595.target_count]

#print axioms Ranges056To070_count

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
