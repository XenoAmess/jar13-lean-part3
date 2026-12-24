module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges084To098
public import FiniteTopologyR865ElevenRoofFiveTwoRelationDispositionBank
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00661To00662
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00662To00663
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00663To00665
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00665To00668
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00668To00715
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00715To00716
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00716To00717
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00717To00718
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00718To00719
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00719To00721
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00721To00722
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00722To00723
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00723To00724
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00724To00725

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem coveredRanges084To098 :
    OriginalTwoRelationDispositionBank (Ranges084To098.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈ ((PairBaseTwoLookupKey00661.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00662.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00663To00665.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00665To00668.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00668To00715.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00715.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00716.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00717.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00718.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00719To00721.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00721.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00722.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00723.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00724.links.map (fun entry => (entry.1, entry.2.model))) ++ [])))))))))))))) := by
    simpa only [Ranges084To098, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00661To00662.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00662To00663.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00663To00665.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00665To00668.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00668To00715.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00715To00716.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00716To00717.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00717To00718.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00718To00719.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00719To00721.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00721To00722.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00722To00723.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00723To00724.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00724To00725.exact_dispositions) (show OriginalTwoRelationDispositionBank ([] : List (Nat × Rows)) from by intro _ _ absent; exact (List.not_mem_nil absent).elim))))))))))))))) member

#print axioms coveredRanges084To098

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
