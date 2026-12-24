module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRoutedRange
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00856To00858
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00858To00860
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00860To00863
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00863To00911
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00911To00913
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00913
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00914
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00915
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00916
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00917
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00918
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00919
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00920To00922
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00922To00924

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def Ranges126To140 : List RoutedRange := [
  ⟨PairBaseTwoLookupAt00856To00858.part, PairBaseTwoLookupAt00856To00858.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00856To00858.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00858To00860.part, PairBaseTwoLookupAt00858To00860.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00858To00860.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00860To00863.part, PairBaseTwoLookupAt00860To00863.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00860To00863.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00863To00911.part, PairBaseTwoLookupAt00863To00911.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00863To00911.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00911To00913.part, PairBaseTwoLookupAt00911To00913.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00911To00913.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00913.part, PairBaseTwoLookupKey00913.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00913.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00914.part, PairBaseTwoLookupKey00914.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00914.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00915.part, PairBaseTwoLookupKey00915.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00915.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00916.part, PairBaseTwoLookupKey00916.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00916.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00917.part, PairBaseTwoLookupKey00917.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00917.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00918.part, PairBaseTwoLookupKey00918.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00918.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00919.part, PairBaseTwoLookupKey00919.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00919.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00920To00922.part, PairBaseTwoLookupAt00920To00922.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00920To00922.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00922To00924.part, PairBaseTwoLookupAt00922To00924.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00922To00924.indexed_routes⟩]

theorem Ranges126To140_count : (Ranges126To140.flatMap (fun entry => entry.part.targets)).length = 4360 := by
  simp only [Ranges126To140, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil, PairBaseTwoLookupAt00856To00858.target_count, PairBaseTwoLookupAt00858To00860.target_count, PairBaseTwoLookupAt00860To00863.target_count, PairBaseTwoLookupAt00863To00911.target_count, PairBaseTwoLookupAt00911To00913.target_count, PairBaseTwoLookupKey00913.target_count, PairBaseTwoLookupKey00914.target_count, PairBaseTwoLookupKey00915.target_count, PairBaseTwoLookupKey00916.target_count, PairBaseTwoLookupKey00917.target_count, PairBaseTwoLookupKey00918.target_count, PairBaseTwoLookupKey00919.target_count, PairBaseTwoLookupAt00920To00922.target_count, PairBaseTwoLookupAt00922To00924.target_count]

#print axioms Ranges126To140_count

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
