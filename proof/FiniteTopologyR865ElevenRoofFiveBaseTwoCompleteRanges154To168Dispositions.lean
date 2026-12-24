module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges154To168
public import FiniteTopologyR865ElevenRoofFiveTwoRelationDispositionBank
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00989To01105
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01105To01109
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01109To01111
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01111To01114
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01114To01117
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01117To01171
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01171To01174
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01174To01177
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01177To01180
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01180To01235
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01235To01237
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01237To01239
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01239To01241
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01241To01243

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem coveredRanges154To168 :
    OriginalTwoRelationDispositionBank (Ranges154To168.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈ ((PairBaseTwoLookupAt00989To01105.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01105To01109.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01109To01111.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01111To01114.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01114To01117.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01117To01171.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01171To01174.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01174To01177.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01177To01180.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01180To01235.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01235To01237.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01237To01239.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01239To01241.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01241To01243.links.map (fun entry => (entry.1, entry.2.model))) ++ [])))))))))))))) := by
    simpa only [Ranges154To168, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00989To01105.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01105To01109.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01109To01111.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01111To01114.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01114To01117.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01117To01171.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01171To01174.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01174To01177.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01177To01180.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01180To01235.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01235To01237.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01237To01239.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01239To01241.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01241To01243.exact_dispositions) (show OriginalTwoRelationDispositionBank ([] : List (Nat × Rows)) from by intro _ _ absent; exact (List.not_mem_nil absent).elim))))))))))))))) member

#print axioms coveredRanges154To168

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
