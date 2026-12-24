module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRoutedRange
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00924To00927
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00927To00975
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00975
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00976To00978
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00978
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00979
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00980
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00981
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00982
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00983
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00984
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00985
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00986
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00987To00989

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def Ranges140To154 : List RoutedRange := [
  ⟨PairBaseTwoLookupAt00924To00927.part, PairBaseTwoLookupAt00924To00927.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00924To00927.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00927To00975.part, PairBaseTwoLookupAt00927To00975.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00927To00975.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00975.part, PairBaseTwoLookupKey00975.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00975.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00976To00978.part, PairBaseTwoLookupAt00976To00978.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00976To00978.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00978.part, PairBaseTwoLookupKey00978.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00978.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00979.part, PairBaseTwoLookupKey00979.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00979.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00980.part, PairBaseTwoLookupKey00980.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00980.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00981.part, PairBaseTwoLookupKey00981.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00981.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00982.part, PairBaseTwoLookupKey00982.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00982.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00983.part, PairBaseTwoLookupKey00983.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00983.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00984.part, PairBaseTwoLookupKey00984.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00984.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00985.part, PairBaseTwoLookupKey00985.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00985.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00986.part, PairBaseTwoLookupKey00986.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00986.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00987To00989.part, PairBaseTwoLookupAt00987To00989.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00987To00989.indexed_routes⟩]

theorem Ranges140To154_count : (Ranges140To154.flatMap (fun entry => entry.part.targets)).length = 4385 := by
  simp only [Ranges140To154, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil, PairBaseTwoLookupAt00924To00927.target_count, PairBaseTwoLookupAt00927To00975.target_count, PairBaseTwoLookupKey00975.target_count, PairBaseTwoLookupAt00976To00978.target_count, PairBaseTwoLookupKey00978.target_count, PairBaseTwoLookupKey00979.target_count, PairBaseTwoLookupKey00980.target_count, PairBaseTwoLookupKey00981.target_count, PairBaseTwoLookupKey00982.target_count, PairBaseTwoLookupKey00983.target_count, PairBaseTwoLookupKey00984.target_count, PairBaseTwoLookupKey00985.target_count, PairBaseTwoLookupKey00986.target_count, PairBaseTwoLookupAt00987To00989.target_count]

#print axioms Ranges140To154_count

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
