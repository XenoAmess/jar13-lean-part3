module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges014To028
public import FiniteTopologyR865ElevenRoofFiveTwoRelationDispositionBank
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00220To00222
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00222To00326
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00326To00329
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00329To00330
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00330To00331
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00331To00332
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00332To00333
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00333To00334
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00334To00335
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00335To00337
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00337To00339
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00339To00341
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00341To00343
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00343To00345

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem coveredRanges014To028 :
    OriginalTwoRelationDispositionBank (Ranges014To028.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈ ((PairBaseTwoLookupAt00220To00222.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00222To00326.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00326To00329.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00329.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00330.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00331.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00332.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00333.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00334.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00335To00337.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00337To00339.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00339To00341.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00341To00343.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00343To00345.links.map (fun entry => (entry.1, entry.2.model))) ++ [])))))))))))))) := by
    simpa only [Ranges014To028, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00220To00222.exact_dispositions) (OriginalTwoRelationDispositionBank.append PairBaseTwoDispositionAt00222To00326.exact_dispositions (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00326To00329.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00329To00330.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00330To00331.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00331To00332.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00332To00333.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00333To00334.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00334To00335.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00335To00337.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00337To00339.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00339To00341.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00341To00343.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00343To00345.exact_dispositions) (show OriginalTwoRelationDispositionBank ([] : List (Nat × Rows)) from by intro _ _ absent; exact (List.not_mem_nil absent).elim))))))))))))))) member

#print axioms coveredRanges014To028

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
