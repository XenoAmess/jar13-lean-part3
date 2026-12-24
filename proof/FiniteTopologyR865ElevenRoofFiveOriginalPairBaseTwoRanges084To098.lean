module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRoutedRange
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00661
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00662
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00663To00665
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00665To00668
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00668To00715
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00715
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00716
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00717
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00718
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00719To00721
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00721
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00722
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00723
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00724

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def Ranges084To098 : List RoutedRange := [
  ⟨PairBaseTwoLookupKey00661.part, PairBaseTwoLookupKey00661.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00661.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00662.part, PairBaseTwoLookupKey00662.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00662.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00663To00665.part, PairBaseTwoLookupAt00663To00665.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00663To00665.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00665To00668.part, PairBaseTwoLookupAt00665To00668.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00665To00668.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00668To00715.part, PairBaseTwoLookupAt00668To00715.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00668To00715.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00715.part, PairBaseTwoLookupKey00715.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00715.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00716.part, PairBaseTwoLookupKey00716.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00716.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00717.part, PairBaseTwoLookupKey00717.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00717.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00718.part, PairBaseTwoLookupKey00718.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00718.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00719To00721.part, PairBaseTwoLookupAt00719To00721.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00719To00721.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00721.part, PairBaseTwoLookupKey00721.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00721.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00722.part, PairBaseTwoLookupKey00722.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00722.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00723.part, PairBaseTwoLookupKey00723.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00723.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00724.part, PairBaseTwoLookupKey00724.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00724.indexed_routes⟩]

theorem Ranges084To098_count : (Ranges084To098.flatMap (fun entry => entry.part.targets)).length = 4258 := by
  simp only [Ranges084To098, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil, PairBaseTwoLookupKey00661.target_count, PairBaseTwoLookupKey00662.target_count, PairBaseTwoLookupAt00663To00665.target_count, PairBaseTwoLookupAt00665To00668.target_count, PairBaseTwoLookupAt00668To00715.target_count, PairBaseTwoLookupKey00715.target_count, PairBaseTwoLookupKey00716.target_count, PairBaseTwoLookupKey00717.target_count, PairBaseTwoLookupKey00718.target_count, PairBaseTwoLookupAt00719To00721.target_count, PairBaseTwoLookupKey00721.target_count, PairBaseTwoLookupKey00722.target_count, PairBaseTwoLookupKey00723.target_count, PairBaseTwoLookupKey00724.target_count]

#print axioms Ranges084To098_count

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
