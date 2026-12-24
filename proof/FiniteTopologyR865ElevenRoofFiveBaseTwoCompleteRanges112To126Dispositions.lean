module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseTwoRanges112To126
public import FiniteTopologyR865ElevenRoofFiveTwoRelationDispositionBank
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00790To00791
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00791To00793
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00793To00795
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00795To00799
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00799To00846
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00846To00847
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00847To00849
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00849To00850
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00850To00851
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00851To00852
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00852To00853
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00853To00854
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00854To00855
public import FiniteTopologyR865ElevenRoofFivePairBaseTwoDispositionAt00855To00856

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete

open Topology MaximalCensusReferee
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem coveredRanges112To126 :
    OriginalTwoRelationDispositionBank (Ranges112To126.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈ ((PairBaseTwoLookupKey00790.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00791To00793.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00793To00795.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00795To00799.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00799To00846.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00846.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupAt00847To00849.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00849.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00850.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00851.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00852.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00853.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00854.links.map (fun entry => (entry.1, entry.2.model))) ++ ((PairBaseTwoLookupKey00855.links.map (fun entry => (entry.1, entry.2.model))) ++ [])))))))))))))) := by
    simpa only [Ranges112To126, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00790To00791.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00791To00793.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00793To00795.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00795To00799.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00799To00846.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00846To00847.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00847To00849.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00849To00850.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00850To00851.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00851To00852.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00852To00853.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00853To00854.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00854To00855.exact_dispositions) (OriginalTwoRelationDispositionBank.append (OriginalTwoRelationDispositionBank.of_basic PairBaseTwoDispositionAt00855To00856.exact_dispositions) (show OriginalTwoRelationDispositionBank ([] : List (Nat × Rows)) from by intro _ _ absent; exact (List.not_mem_nil absent).elim))))))))))))))) member

#print axioms coveredRanges112To126

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseTwoComplete
