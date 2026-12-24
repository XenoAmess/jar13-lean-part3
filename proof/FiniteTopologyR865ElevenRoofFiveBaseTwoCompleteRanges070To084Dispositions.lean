module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges070To084
public import FiniteTopologyR865ElevenRoofFiveTwoRelationDispositionBank
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00595To00596
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00596To00598
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00598To00599
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00599To00601
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00601To00604
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00604To00650
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00650To00652
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00652To00653
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00653To00654
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00654To00655
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00655To00657
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00657To00659
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00659To00660
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00660To00661

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem coveredRanges070To084 :
    OriginalTwoRelationDispositionBank (Ranges070To084.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈ ((PairBaseTwoLookupKey00595.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00596To00598.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00598.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00599To00601.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00601To00604.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00604To00650.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00650To00652.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00652.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00653.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00654.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00655To00657.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00657To00659.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00659.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00660.links.map (fun entry => (entry.1, entry.2.model))) ++ [])))))))))))))) := by
    simpa only [Ranges070To084, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00595To00596.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00596To00598.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00598To00599.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00599To00601.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00601To00604.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00604To00650.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00650To00652.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00652To00653.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00653To00654.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00654To00655.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00655To00657.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00657To00659.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00659To00660.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00660To00661.exact_dispositions) (show OriginalTwoRelationDispositionBank ([] : List (Nat × Rows)) from by intro _ _ absent; exact (List.not_mem_nil absent).elim))))))))))))))) member

#print axioms coveredRanges070To084

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
