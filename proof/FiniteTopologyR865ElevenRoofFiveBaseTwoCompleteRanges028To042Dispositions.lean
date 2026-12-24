module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges028To042
public import FiniteTopologyR865ElevenRoofFiveTwoRelationDispositionBank
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00345To00347
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00347To00350
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00350To00391
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00391To00393
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00393To00394
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00394To00395
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00395To00396
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00396To00397
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00397To00398
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00398To00399
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00399To00401
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00401To00403
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00403To00405
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00405To00407

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem coveredRanges028To042 :
    OriginalTwoRelationDispositionBank (Ranges028To042.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈ ((PairBaseTwoLookupAt00345To00347.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00347To00350.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00350To00391.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00391To00393.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00393.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00394.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00395.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00396.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00397.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00398.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00399To00401.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00401To00403.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00403To00405.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00405To00407.links.map (fun entry => (entry.1, entry.2.model))) ++ [])))))))))))))) := by
    simpa only [Ranges028To042, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00345To00347.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00347To00350.exact_dispositions) (OriginalTwoRelationDispositionBank.append PairBaseTwoDispositionAt00350To00391.exact_dispositions (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00391To00393.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00393To00394.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00394To00395.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00395To00396.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00396To00397.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00397To00398.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00398To00399.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00399To00401.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00401To00403.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00403To00405.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00405To00407.exact_dispositions) (show OriginalTwoRelationDispositionBank ([] : List (Nat × Rows)) from by intro _ _ absent; exact (List.not_mem_nil absent).elim))))))))))))))) member

#print axioms coveredRanges028To042

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
