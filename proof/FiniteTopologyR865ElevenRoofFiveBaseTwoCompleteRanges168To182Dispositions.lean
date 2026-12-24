module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges168To182
public import FiniteTopologyR865ElevenRoofFiveTwoRelationDispositionBank
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01243To01245
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01245To01300
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01300To01303
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01303To01306
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01306To01309
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01309To01366
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01366To01368
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01368To01370
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01370To01372
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01372To01375
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01375To01431
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01431To01433
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01433To01435
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt01435To01437

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem coveredRanges168To182 :
    OriginalTwoRelationDispositionBank (Ranges168To182.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈ ((PairBaseTwoLookupAt01243To01245.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01245To01300.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01300To01303.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01303To01306.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01306To01309.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01309To01366.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01366To01368.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01368To01370.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01370To01372.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01372To01375.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01375To01431.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01431To01433.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01433To01435.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt01435To01437.links.map (fun entry => (entry.1, entry.2.model))) ++ [])))))))))))))) := by
    simpa only [Ranges168To182, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01243To01245.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01245To01300.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01300To01303.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01303To01306.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01306To01309.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01309To01366.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01366To01368.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01368To01370.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01370To01372.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01372To01375.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01375To01431.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01431To01433.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01433To01435.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt01435To01437.exact_dispositions) (show OriginalTwoRelationDispositionBank ([] : List (Nat × Rows)) from by intro _ _ absent; exact (List.not_mem_nil absent).elim))))))))))))))) member

#print axioms coveredRanges168To182

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
