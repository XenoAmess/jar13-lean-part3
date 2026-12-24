module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRoutedRange
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00790
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00791To00793
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00793To00795
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00795To00799
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00799To00846
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00846
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt00847To00849
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00849
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00850
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00851
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00852
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00853
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00854
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupKey00855

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def Ranges112To126 : List RoutedRange := [
  ⟨PairBaseTwoLookupKey00790.part, PairBaseTwoLookupKey00790.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00790.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00791To00793.part, PairBaseTwoLookupAt00791To00793.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00791To00793.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00793To00795.part, PairBaseTwoLookupAt00793To00795.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00793To00795.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00795To00799.part, PairBaseTwoLookupAt00795To00799.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00795To00799.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00799To00846.part, PairBaseTwoLookupAt00799To00846.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00799To00846.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00846.part, PairBaseTwoLookupKey00846.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00846.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt00847To00849.part, PairBaseTwoLookupAt00847To00849.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt00847To00849.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00849.part, PairBaseTwoLookupKey00849.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00849.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00850.part, PairBaseTwoLookupKey00850.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00850.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00851.part, PairBaseTwoLookupKey00851.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00851.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00852.part, PairBaseTwoLookupKey00852.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00852.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00853.part, PairBaseTwoLookupKey00853.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00853.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00854.part, PairBaseTwoLookupKey00854.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00854.indexed_routes⟩,
  ⟨PairBaseTwoLookupKey00855.part, PairBaseTwoLookupKey00855.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupKey00855.indexed_routes⟩]

theorem Ranges112To126_count : (Ranges112To126.flatMap (fun entry => entry.part.targets)).length = 4245 := by
  simp only [Ranges112To126, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil, PairBaseTwoLookupKey00790.target_count, PairBaseTwoLookupAt00791To00793.target_count, PairBaseTwoLookupAt00793To00795.target_count, PairBaseTwoLookupAt00795To00799.target_count, PairBaseTwoLookupAt00799To00846.target_count, PairBaseTwoLookupKey00846.target_count, PairBaseTwoLookupAt00847To00849.target_count, PairBaseTwoLookupKey00849.target_count, PairBaseTwoLookupKey00850.target_count, PairBaseTwoLookupKey00851.target_count, PairBaseTwoLookupKey00852.target_count, PairBaseTwoLookupKey00853.target_count, PairBaseTwoLookupKey00854.target_count, PairBaseTwoLookupKey00855.target_count]

#print axioms Ranges112To126_count

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
