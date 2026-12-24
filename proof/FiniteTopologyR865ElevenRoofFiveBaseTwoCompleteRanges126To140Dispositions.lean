module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges126To140
public import FiniteTopologyR865ElevenRoofFiveTwoRelationDispositionBank
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00856To00858
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00858To00860
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00860To00863
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00863To00911
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00911To00913
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00913To00914
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00914To00915
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00915To00916
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00916To00917
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00917To00918
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00918To00919
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00919To00920
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00920To00922
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00922To00924

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem coveredRanges126To140 :
    OriginalTwoRelationDispositionBank (Ranges126To140.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈ ((PairBaseTwoLookupAt00856To00858.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00858To00860.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00860To00863.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00863To00911.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00911To00913.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00913.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00914.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00915.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00916.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00917.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00918.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00919.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00920To00922.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00922To00924.links.map (fun entry => (entry.1, entry.2.model))) ++ [])))))))))))))) := by
    simpa only [Ranges126To140, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00856To00858.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00858To00860.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00860To00863.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00863To00911.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00911To00913.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00913To00914.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00914To00915.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00915To00916.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00916To00917.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00917To00918.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00918To00919.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00919To00920.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00920To00922.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00922To00924.exact_dispositions) (show OriginalTwoRelationDispositionBank ([] : List (Nat × Rows)) from by intro _ _ absent; exact (List.not_mem_nil absent).elim))))))))))))))) member

#print axioms coveredRanges126To140

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
