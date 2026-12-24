module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRoutedRange
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00725
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00726
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00727
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00728To00730
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00730To00732
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00732To00734
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00734To00781
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00781
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00782
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00783To00785
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00785
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00786
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00787
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00788To00790

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def Ranges098To112 : List RoutedRange := [
  ⟨PairBaseTwoLookupKey00725.part, PairBaseTwoLookupKey00725.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00725.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00726.part, PairBaseTwoLookupKey00726.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00726.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00727.part, PairBaseTwoLookupKey00727.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00727.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00728To00730.part, PairBaseTwoLookupAt00728To00730.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00728To00730.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00730To00732.part, PairBaseTwoLookupAt00730To00732.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00730To00732.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00732To00734.part, PairBaseTwoLookupAt00732To00734.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00732To00734.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00734To00781.part, PairBaseTwoLookupAt00734To00781.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00734To00781.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00781.part, PairBaseTwoLookupKey00781.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00781.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00782.part, PairBaseTwoLookupKey00782.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00782.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00783To00785.part, PairBaseTwoLookupAt00783To00785.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00783To00785.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00785.part, PairBaseTwoLookupKey00785.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00785.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00786.part, PairBaseTwoLookupKey00786.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00786.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00787.part, PairBaseTwoLookupKey00787.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00787.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00788To00790.part, PairBaseTwoLookupAt00788To00790.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00788To00790.indexed_routes⟩]

theorem Ranges098To112_count : (Ranges098To112.flatMap (fun entry => entry.part.targets)).length = 3999 := by
  simp only [Ranges098To112, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil, PairBaseTwoLookupKey00725.target_count, PairBaseTwoLookupKey00726.target_count, PairBaseTwoLookupKey00727.target_count, PairBaseTwoLookupAt00728To00730.target_count, PairBaseTwoLookupAt00730To00732.target_count, PairBaseTwoLookupAt00732To00734.target_count, PairBaseTwoLookupAt00734To00781.target_count, PairBaseTwoLookupKey00781.target_count, PairBaseTwoLookupKey00782.target_count, PairBaseTwoLookupAt00783To00785.target_count, PairBaseTwoLookupKey00785.target_count, PairBaseTwoLookupKey00786.target_count, PairBaseTwoLookupKey00787.target_count, PairBaseTwoLookupAt00788To00790.target_count]

#print axioms Ranges098To112_count

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
