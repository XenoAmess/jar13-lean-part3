module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges196To202
public import FiniteTopologyR865ElevenRoofFiveTwoRelationDispositionBank
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01757To01785
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01785To01823
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01823To01886
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01886To01950
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01950To01978
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01978To04096

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem coveredRanges196To202 :
    OriginalTwoRelationDispositionBank (Ranges196To202.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈ ((PairBaseTwoLookupAt01757To01785.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01785To01823.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01823To01886.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01886To01950.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01950To01978.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01978To04096.links.map (fun entry => (entry.1, entry.2.model))) ++ [])))))) := by
    simpa only [Ranges196To202, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01757To01785.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01785To01823.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01823To01886.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01886To01950.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01950To01978.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01978To04096.exact_dispositions) (show OriginalTwoRelationDispositionBank ([] : List (Nat × Rows)) from by intro _ _ absent; exact (List.not_mem_nil absent).elim))))))) member

#print axioms coveredRanges196To202

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
