module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRoutedRange
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00989To01105
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01105To01109
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01109To01111
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01111To01114
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01114To01117
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01117To01171
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01171To01174
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01174To01177
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01177To01180
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01180To01235
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01235To01237
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01237To01239
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01239To01241
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01241To01243

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def Ranges154To168 : List RoutedRange := [
  ⟨PairBaseTwoLookupAt00989To01105.part, PairBaseTwoLookupAt00989To01105.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00989To01105.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01105To01109.part, PairBaseTwoLookupAt01105To01109.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01105To01109.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01109To01111.part, PairBaseTwoLookupAt01109To01111.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01109To01111.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01111To01114.part, PairBaseTwoLookupAt01111To01114.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01111To01114.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01114To01117.part, PairBaseTwoLookupAt01114To01117.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01114To01117.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01117To01171.part, PairBaseTwoLookupAt01117To01171.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01117To01171.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01171To01174.part, PairBaseTwoLookupAt01171To01174.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01171To01174.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01174To01177.part, PairBaseTwoLookupAt01174To01177.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01174To01177.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01177To01180.part, PairBaseTwoLookupAt01177To01180.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01177To01180.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01180To01235.part, PairBaseTwoLookupAt01180To01235.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01180To01235.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01235To01237.part, PairBaseTwoLookupAt01235To01237.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01235To01237.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01237To01239.part, PairBaseTwoLookupAt01237To01239.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01237To01239.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01239To01241.part, PairBaseTwoLookupAt01239To01241.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01239To01241.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01241To01243.part, PairBaseTwoLookupAt01241To01243.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01241To01243.indexed_routes⟩]

theorem Ranges154To168_count : (Ranges154To168.flatMap (fun entry => entry.part.targets)).length = 4837 := by
  simp only [Ranges154To168, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil, PairBaseTwoLookupAt00989To01105.target_count, PairBaseTwoLookupAt01105To01109.target_count, PairBaseTwoLookupAt01109To01111.target_count, PairBaseTwoLookupAt01111To01114.target_count, PairBaseTwoLookupAt01114To01117.target_count, PairBaseTwoLookupAt01117To01171.target_count, PairBaseTwoLookupAt01171To01174.target_count, PairBaseTwoLookupAt01174To01177.target_count, PairBaseTwoLookupAt01177To01180.target_count, PairBaseTwoLookupAt01180To01235.target_count, PairBaseTwoLookupAt01235To01237.target_count, PairBaseTwoLookupAt01237To01239.target_count, PairBaseTwoLookupAt01239To01241.target_count, PairBaseTwoLookupAt01241To01243.target_count]

#print axioms Ranges154To168_count

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
