module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges182To196
public import FiniteTopologyR865ElevenRoofFiveTwoRelationDispositionBank
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01437To01495
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01495To01496
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01496To01497
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01497To01498
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01498To01499
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01499To01501
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01501To01560
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01560To01565
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01565To01625
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01625To01628
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01628To01657
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01657To01692
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01692To01721
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01721To01757

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem coveredRanges182To196 :
    OriginalTwoRelationDispositionBank (Ranges182To196.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈ ((PairBaseTwoLookupAt01437To01495.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey01495.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey01496.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey01497.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey01498.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01499To01501.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01501To01560.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01560To01565.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01565To01625.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01625To01628.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01628To01657.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01657To01692.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01692To01721.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01721To01757.links.map (fun entry => (entry.1, entry.2.model))) ++ [])))))))))))))) := by
    simpa only [Ranges182To196, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01437To01495.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01495To01496.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01496To01497.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01497To01498.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01498To01499.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01499To01501.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01501To01560.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01560To01565.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01565To01625.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01625To01628.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01628To01657.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01657To01692.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01692To01721.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01721To01757.exact_dispositions) (show OriginalTwoRelationDispositionBank ([] : List (Nat × Rows)) from by intro _ _ absent; exact (List.not_mem_nil absent).elim))))))))))))))) member

#print axioms coveredRanges182To196

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
