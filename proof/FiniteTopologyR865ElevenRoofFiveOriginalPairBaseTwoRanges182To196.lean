module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRoutedRange
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01437To01495
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey01495
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey01496
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey01497
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey01498
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01499To01501
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01501To01560
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01560To01565
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01565To01625
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01625To01628
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01628To01657
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01657To01692
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01692To01721
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01721To01757

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def Ranges182To196 : List RoutedRange := [
  ⟨PairBaseTwoLookupAt01437To01495.part, PairBaseTwoLookupAt01437To01495.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01437To01495.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey01495.part, PairBaseTwoLookupKey01495.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey01495.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey01496.part, PairBaseTwoLookupKey01496.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey01496.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey01497.part, PairBaseTwoLookupKey01497.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey01497.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey01498.part, PairBaseTwoLookupKey01498.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey01498.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01499To01501.part, PairBaseTwoLookupAt01499To01501.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01499To01501.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01501To01560.part, PairBaseTwoLookupAt01501To01560.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01501To01560.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01560To01565.part, PairBaseTwoLookupAt01560To01565.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01560To01565.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01565To01625.part, PairBaseTwoLookupAt01565To01625.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01565To01625.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01625To01628.part, PairBaseTwoLookupAt01625To01628.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01625To01628.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01628To01657.part, PairBaseTwoLookupAt01628To01657.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01628To01657.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01657To01692.part, PairBaseTwoLookupAt01657To01692.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01657To01692.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01692To01721.part, PairBaseTwoLookupAt01692To01721.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01692To01721.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01721To01757.part, PairBaseTwoLookupAt01721To01757.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01721To01757.indexed_routes⟩]

theorem Ranges182To196_count : (Ranges182To196.flatMap (fun entry => entry.part.targets)).length = 4475 := by
  simp only [Ranges182To196, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil, PairBaseTwoLookupAt01437To01495.target_count, PairBaseTwoLookupKey01495.target_count, PairBaseTwoLookupKey01496.target_count, PairBaseTwoLookupKey01497.target_count, PairBaseTwoLookupKey01498.target_count, PairBaseTwoLookupAt01499To01501.target_count, PairBaseTwoLookupAt01501To01560.target_count, PairBaseTwoLookupAt01560To01565.target_count, PairBaseTwoLookupAt01565To01625.target_count, PairBaseTwoLookupAt01625To01628.target_count, PairBaseTwoLookupAt01628To01657.target_count, PairBaseTwoLookupAt01657To01692.target_count, PairBaseTwoLookupAt01692To01721.target_count, PairBaseTwoLookupAt01721To01757.target_count]

#print axioms Ranges182To196_count

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
