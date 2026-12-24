module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRoutedRange
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01243To01245
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01245To01300
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01300To01303
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01303To01306
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01306To01309
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01309To01366
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01366To01368
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01368To01370
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01370To01372
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01372To01375
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01375To01431
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01431To01433
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01433To01435
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01435To01437

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def Ranges168To182 : List RoutedRange := [
  ⟨PairBaseTwoLookupAt01243To01245.part, PairBaseTwoLookupAt01243To01245.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01243To01245.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01245To01300.part, PairBaseTwoLookupAt01245To01300.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01245To01300.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01300To01303.part, PairBaseTwoLookupAt01300To01303.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01300To01303.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01303To01306.part, PairBaseTwoLookupAt01303To01306.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01303To01306.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01306To01309.part, PairBaseTwoLookupAt01306To01309.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01306To01309.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01309To01366.part, PairBaseTwoLookupAt01309To01366.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01309To01366.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01366To01368.part, PairBaseTwoLookupAt01366To01368.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01366To01368.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01368To01370.part, PairBaseTwoLookupAt01368To01370.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01368To01370.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01370To01372.part, PairBaseTwoLookupAt01370To01372.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01370To01372.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01372To01375.part, PairBaseTwoLookupAt01372To01375.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01372To01375.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01375To01431.part, PairBaseTwoLookupAt01375To01431.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01375To01431.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01431To01433.part, PairBaseTwoLookupAt01431To01433.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01431To01433.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01433To01435.part, PairBaseTwoLookupAt01433To01435.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01433To01435.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01435To01437.part, PairBaseTwoLookupAt01435To01437.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01435To01437.indexed_routes⟩]

theorem Ranges168To182_count : (Ranges168To182.flatMap (fun entry => entry.part.targets)).length = 4605 := by
  simp only [Ranges168To182, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil, PairBaseTwoLookupAt01243To01245.target_count, PairBaseTwoLookupAt01245To01300.target_count, PairBaseTwoLookupAt01300To01303.target_count, PairBaseTwoLookupAt01303To01306.target_count, PairBaseTwoLookupAt01306To01309.target_count, PairBaseTwoLookupAt01309To01366.target_count, PairBaseTwoLookupAt01366To01368.target_count, PairBaseTwoLookupAt01368To01370.target_count, PairBaseTwoLookupAt01370To01372.target_count, PairBaseTwoLookupAt01372To01375.target_count, PairBaseTwoLookupAt01375To01431.target_count, PairBaseTwoLookupAt01431To01433.target_count, PairBaseTwoLookupAt01433To01435.target_count, PairBaseTwoLookupAt01435To01437.target_count]

#print axioms Ranges168To182_count

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
