module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges140To154
public import FiniteTopologyR865ElevenRoofFiveTwoRelationDispositionBank
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00924To00927
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00927To00975
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00975To00976
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00976To00978
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00978To00979
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00979To00980
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00980To00981
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00981To00982
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00982To00983
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00983To00984
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00984To00985
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00985To00986
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00986To00987
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00987To00989

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem coveredRanges140To154 :
    OriginalTwoRelationDispositionBank (Ranges140To154.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈ ((PairBaseTwoLookupAt00924To00927.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00927To00975.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00975.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00976To00978.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00978.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00979.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00980.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00981.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00982.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00983.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00984.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00985.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00986.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00987To00989.links.map (fun entry => (entry.1, entry.2.model))) ++ [])))))))))))))) := by
    simpa only [Ranges140To154, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00924To00927.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00927To00975.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00975To00976.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00976To00978.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00978To00979.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00979To00980.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00980To00981.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00981To00982.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00982To00983.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00983To00984.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00984To00985.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00985To00986.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00986To00987.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00987To00989.exact_dispositions) (show OriginalTwoRelationDispositionBank ([] : List (Nat × Rows)) from by intro _ _ absent; exact (List.not_mem_nil absent).elim))))))))))))))) member

#print axioms coveredRanges140To154

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
