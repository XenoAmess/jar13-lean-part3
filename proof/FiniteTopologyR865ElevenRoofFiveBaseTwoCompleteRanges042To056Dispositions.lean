module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges042To056
public import FiniteTopologyR865ElevenRoofFiveTwoRelationDispositionBank
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00407To00409
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00409To00411
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00411To00413
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00413To00455
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00455To00457
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00457To00458
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00458To00459
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00459To00460
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00460To00461
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00461To00462
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00462To00463
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00463To00465
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00465To00467
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00467To00469

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem coveredRanges042To056 :
    OriginalTwoRelationDispositionBank (Ranges042To056.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈ ((PairBaseTwoLookupAt00407To00409.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00409To00411.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00411To00413.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00413To00455.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00455To00457.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00457.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00458.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00459.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00460.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00461.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00462.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00463To00465.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00465To00467.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00467To00469.links.map (fun entry => (entry.1, entry.2.model))) ++ [])))))))))))))) := by
    simpa only [Ranges042To056, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00407To00409.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00409To00411.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00411To00413.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00413To00455.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00455To00457.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00457To00458.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00458To00459.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00459To00460.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00460To00461.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00461To00462.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00462To00463.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00463To00465.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00465To00467.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00467To00469.exact_dispositions) (show OriginalTwoRelationDispositionBank ([] : List (Nat × Rows)) from by intro _ _ absent; exact (List.not_mem_nil absent).elim))))))))))))))) member

#print axioms coveredRanges042To056

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
