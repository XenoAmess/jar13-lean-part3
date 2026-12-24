module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges056To070
public import FiniteTopologyR865ElevenRoofFiveTwoRelationDispositionBank
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00469To00471
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00471To00472
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00472To00473
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00473To00474
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00474To00475
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00475To00477
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00477To00585
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00585To00587
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00587To00588
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00588To00589
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00589To00590
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00590To00591
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00591To00593
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00593To00595

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem coveredRanges056To070 :
    OriginalTwoRelationDispositionBank (Ranges056To070.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈ ((PairBaseTwoLookupAt00469To00471.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00471.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00472.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00473.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00474.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00475To00477.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00477To00585.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00585To00587.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00587.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00588.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00589.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00590.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00591To00593.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00593To00595.links.map (fun entry => (entry.1, entry.2.model))) ++ [])))))))))))))) := by
    simpa only [Ranges056To070, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00469To00471.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00471To00472.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00472To00473.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00473To00474.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00474To00475.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00475To00477.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00477To00585.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00585To00587.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00587To00588.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00588To00589.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00589To00590.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00590To00591.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00591To00593.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00593To00595.exact_dispositions) (show OriginalTwoRelationDispositionBank ([] : List (Nat × Rows)) from by intro _ _ absent; exact (List.not_mem_nil absent).elim))))))))))))))) member

#print axioms coveredRanges056To070

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
