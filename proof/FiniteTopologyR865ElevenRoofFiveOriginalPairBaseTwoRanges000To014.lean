module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRoutedRange
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00000To00198
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00198To00200
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00200To00202
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00202
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00203
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00204
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00205
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00206
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00207To00209
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00209To00212
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00212To00214
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00214To00216
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00216To00218
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00218To00220

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def Ranges000To014 : List RoutedRange := [
  ⟨PairBaseTwoLookupAt00000To00198.part, PairBaseTwoLookupAt00000To00198.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00000To00198.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00198To00200.part, PairBaseTwoLookupAt00198To00200.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00198To00200.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00200To00202.part, PairBaseTwoLookupAt00200To00202.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00200To00202.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00202.part, PairBaseTwoLookupKey00202.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00202.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00203.part, PairBaseTwoLookupKey00203.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00203.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00204.part, PairBaseTwoLookupKey00204.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00204.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00205.part, PairBaseTwoLookupKey00205.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00205.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00206.part, PairBaseTwoLookupKey00206.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00206.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00207To00209.part, PairBaseTwoLookupAt00207To00209.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00207To00209.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00209To00212.part, PairBaseTwoLookupAt00209To00212.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00209To00212.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00212To00214.part, PairBaseTwoLookupAt00212To00214.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00212To00214.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00214To00216.part, PairBaseTwoLookupAt00214To00216.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00214To00216.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00216To00218.part, PairBaseTwoLookupAt00216To00218.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00216To00218.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00218To00220.part, PairBaseTwoLookupAt00218To00220.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00218To00220.indexed_routes⟩]

theorem Ranges000To014_count : (Ranges000To014.flatMap (fun entry => entry.part.targets)).length = 4358 := by
  simp only [Ranges000To014, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil, PairBaseTwoLookupAt00000To00198.target_count, PairBaseTwoLookupAt00198To00200.target_count, PairBaseTwoLookupAt00200To00202.target_count, PairBaseTwoLookupKey00202.target_count, PairBaseTwoLookupKey00203.target_count, PairBaseTwoLookupKey00204.target_count, PairBaseTwoLookupKey00205.target_count, PairBaseTwoLookupKey00206.target_count, PairBaseTwoLookupAt00207To00209.target_count, PairBaseTwoLookupAt00209To00212.target_count, PairBaseTwoLookupAt00212To00214.target_count, PairBaseTwoLookupAt00214To00216.target_count, PairBaseTwoLookupAt00216To00218.target_count, PairBaseTwoLookupAt00218To00220.target_count]

#print axioms Ranges000To014_count

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
