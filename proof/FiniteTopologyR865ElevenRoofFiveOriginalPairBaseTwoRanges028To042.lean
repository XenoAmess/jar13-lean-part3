module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRoutedRange
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00345To00347
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00347To00350
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00350To00391
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00391To00393
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00393
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00394
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00395
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00396
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00397
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00398
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00399To00401
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00401To00403
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00403To00405
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00405To00407

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def Ranges028To042 : List RoutedRange := [
  ⟨PairBaseTwoLookupAt00345To00347.part, PairBaseTwoLookupAt00345To00347.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00345To00347.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00347To00350.part, PairBaseTwoLookupAt00347To00350.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00347To00350.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00350To00391.part, PairBaseTwoLookupAt00350To00391.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00350To00391.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00391To00393.part, PairBaseTwoLookupAt00391To00393.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00391To00393.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00393.part, PairBaseTwoLookupKey00393.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00393.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00394.part, PairBaseTwoLookupKey00394.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00394.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00395.part, PairBaseTwoLookupKey00395.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00395.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00396.part, PairBaseTwoLookupKey00396.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00396.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00397.part, PairBaseTwoLookupKey00397.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00397.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00398.part, PairBaseTwoLookupKey00398.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00398.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00399To00401.part, PairBaseTwoLookupAt00399To00401.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00399To00401.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00401To00403.part, PairBaseTwoLookupAt00401To00403.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00401To00403.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00403To00405.part, PairBaseTwoLookupAt00403To00405.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00403To00405.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00405To00407.part, PairBaseTwoLookupAt00405To00407.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00405To00407.indexed_routes⟩]

theorem Ranges028To042_count : (Ranges028To042.flatMap (fun entry => entry.part.targets)).length = 4173 := by
  simp only [Ranges028To042, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil, PairBaseTwoLookupAt00345To00347.target_count, PairBaseTwoLookupAt00347To00350.target_count, PairBaseTwoLookupAt00350To00391.target_count, PairBaseTwoLookupAt00391To00393.target_count, PairBaseTwoLookupKey00393.target_count, PairBaseTwoLookupKey00394.target_count, PairBaseTwoLookupKey00395.target_count, PairBaseTwoLookupKey00396.target_count, PairBaseTwoLookupKey00397.target_count, PairBaseTwoLookupKey00398.target_count, PairBaseTwoLookupAt00399To00401.target_count, PairBaseTwoLookupAt00401To00403.target_count, PairBaseTwoLookupAt00403To00405.target_count, PairBaseTwoLookupAt00405To00407.target_count]

#print axioms Ranges028To042_count

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
