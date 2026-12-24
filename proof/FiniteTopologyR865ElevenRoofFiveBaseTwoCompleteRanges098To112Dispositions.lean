module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges098To112
public import FiniteTopologyR865ElevenRoofFiveTwoRelationDispositionBank
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00725To00726
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00726To00727
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00727To00728
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00728To00730
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00730To00732
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00732To00734
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00734To00781
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00781To00782
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00782To00783
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00783To00785
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00785To00786
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00786To00787
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00787To00788
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00788To00790

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem coveredRanges098To112 :
    OriginalTwoRelationDispositionBank (Ranges098To112.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈ ((PairBaseTwoLookupKey00725.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00726.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00727.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00728To00730.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00730To00732.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00732To00734.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00734To00781.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00781.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00782.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00783To00785.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00785.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00786.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00787.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00788To00790.links.map (fun entry => (entry.1, entry.2.model))) ++ [])))))))))))))) := by
    simpa only [Ranges098To112, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00725To00726.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00726To00727.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00727To00728.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00728To00730.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00730To00732.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00732To00734.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00734To00781.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00781To00782.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00782To00783.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00783To00785.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00785To00786.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00786To00787.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00787To00788.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00788To00790.exact_dispositions) (show OriginalTwoRelationDispositionBank ([] : List (Nat × Rows)) from by intro _ _ absent; exact (List.not_mem_nil absent).elim))))))))))))))) member

#print axioms coveredRanges098To112

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
