module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRoutedRange
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01757To01785
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01785To01823
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01823To01886
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01886To01950
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01950To01978
public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoLookupAt01978To04096

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def Ranges196To202 : List RoutedRange := [
  ⟨PairBaseTwoLookupAt01757To01785.part, PairBaseTwoLookupAt01757To01785.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01757To01785.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01785To01823.part, PairBaseTwoLookupAt01785To01823.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01785To01823.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01823To01886.part, PairBaseTwoLookupAt01823To01886.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01823To01886.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01886To01950.part, PairBaseTwoLookupAt01886To01950.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01886To01950.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01950To01978.part, PairBaseTwoLookupAt01950To01978.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01950To01978.indexed_routes⟩,
  ⟨PairBaseTwoLookupAt01978To04096.part, PairBaseTwoLookupAt01978To04096.links.map (fun entry => (entry.1, entry.2.model)), PairBaseTwoLookupAt01978To04096.indexed_routes⟩]

theorem Ranges196To202_count : (Ranges196To202.flatMap (fun entry => entry.part.targets)).length = 1964 := by
  simp only [Ranges196To202, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil, PairBaseTwoLookupAt01757To01785.target_count, PairBaseTwoLookupAt01785To01823.target_count, PairBaseTwoLookupAt01823To01886.target_count, PairBaseTwoLookupAt01886To01950.target_count, PairBaseTwoLookupAt01950To01978.target_count, PairBaseTwoLookupAt01978To04096.target_count]

#print axioms Ranges196To202_count

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
