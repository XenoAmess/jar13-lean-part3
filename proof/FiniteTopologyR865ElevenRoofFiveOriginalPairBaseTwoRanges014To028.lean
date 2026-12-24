module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRoutedRange
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00220To00222
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00222To00326
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00326To00329
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00329
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00330
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00331
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00332
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00333
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00334
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00335To00337
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00337To00339
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00339To00341
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00341To00343
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00343To00345

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def Ranges014To028 : List RoutedRange := [
  ⟨PairBaseTwoLookupAt00220To00222.part, PairBaseTwoLookupAt00220To00222.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00220To00222.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00222To00326.part, PairBaseTwoLookupAt00222To00326.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00222To00326.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00326To00329.part, PairBaseTwoLookupAt00326To00329.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00326To00329.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00329.part, PairBaseTwoLookupKey00329.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00329.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00330.part, PairBaseTwoLookupKey00330.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00330.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00331.part, PairBaseTwoLookupKey00331.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00331.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00332.part, PairBaseTwoLookupKey00332.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00332.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00333.part, PairBaseTwoLookupKey00333.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00333.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00334.part, PairBaseTwoLookupKey00334.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00334.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00335To00337.part, PairBaseTwoLookupAt00335To00337.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00335To00337.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00337To00339.part, PairBaseTwoLookupAt00337To00339.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00337To00339.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00339To00341.part, PairBaseTwoLookupAt00339To00341.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00339To00341.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00341To00343.part, PairBaseTwoLookupAt00341To00343.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00341To00343.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00343To00345.part, PairBaseTwoLookupAt00343To00345.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00343To00345.indexed_routes⟩]

theorem Ranges014To028_count : (Ranges014To028.flatMap (fun entry => entry.part.targets)).length = 4252 := by
  simp only [Ranges014To028, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil, PairBaseTwoLookupAt00220To00222.target_count, PairBaseTwoLookupAt00222To00326.target_count, PairBaseTwoLookupAt00326To00329.target_count, PairBaseTwoLookupKey00329.target_count, PairBaseTwoLookupKey00330.target_count, PairBaseTwoLookupKey00331.target_count, PairBaseTwoLookupKey00332.target_count, PairBaseTwoLookupKey00333.target_count, PairBaseTwoLookupKey00334.target_count, PairBaseTwoLookupAt00335To00337.target_count, PairBaseTwoLookupAt00337To00339.target_count, PairBaseTwoLookupAt00339To00341.target_count, PairBaseTwoLookupAt00341To00343.target_count, PairBaseTwoLookupAt00343To00345.target_count]

#print axioms Ranges014To028_count

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
