module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges000To014
public import FiniteTopologyR865ElevenRoofFiveTwoRelationDispositionBank
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00000To00198
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00198To00200
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00200To00202
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00202To00203
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00203To00204
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00204To00205
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00205To00206
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00206To00207
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00207To00209
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00209To00212
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00212To00214
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00214To00216
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00216To00218
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00218To00220

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem coveredRanges000To014 :
    OriginalTwoRelationDispositionBank (Ranges000To014.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈ ((PairBaseTwoLookupAt00000To00198.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00198To00200.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00200To00202.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00202.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00203.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00204.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00205.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00206.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00207To00209.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00209To00212.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00212To00214.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00214To00216.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00216To00218.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00218To00220.links.map (fun entry => (entry.1, entry.2.model))) ++ [])))))))))))))) := by
    simpa only [Ranges000To014, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (OriginalTwoRelationDispositionBank.append PairBaseTwoDispositionAt00000To00198.exact_dispositions (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00198To00200.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00200To00202.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00202To00203.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00203To00204.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00204To00205.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00205To00206.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00206To00207.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00207To00209.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00209To00212.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00212To00214.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00214To00216.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00216To00218.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00218To00220.exact_dispositions) (show OriginalTwoRelationDispositionBank ([] : List (Nat × Rows)) from by intro _ _ absent; exact (List.not_mem_nil absent).elim))))))))))))))) member

#print axioms coveredRanges000To014

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
