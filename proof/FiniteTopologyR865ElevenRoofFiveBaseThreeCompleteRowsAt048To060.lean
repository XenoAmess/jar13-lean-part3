module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseThreeComplete
public import FiniteTopologyR865ElevenRoofFivePairBaseFourFirstLoss
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00590To00591
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00591To00594
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00594To00596
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00596To00598
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00598To00600
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00600To00606
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00606To00652
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00652To00654
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00654To00655
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00655To00658
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00658To00661
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00661To00663

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def RowsAt048To060 : List RoutedRange := [
  ⟨PairBaseThreeAt00590To00591.part, PairBaseThreeAt00590To00591.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00590To00591.indexed_routes⟩,
  ⟨PairBaseThreeAt00591To00594.part, PairBaseThreeAt00591To00594.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00591To00594.indexed_routes⟩,
  ⟨PairBaseThreeAt00594To00596.part, PairBaseThreeAt00594To00596.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00594To00596.indexed_routes⟩,
  ⟨PairBaseThreeAt00596To00598.part, PairBaseThreeAt00596To00598.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00596To00598.indexed_routes⟩,
  ⟨PairBaseThreeAt00598To00600.part, PairBaseThreeAt00598To00600.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00598To00600.indexed_routes⟩,
  ⟨PairBaseThreeAt00600To00606.part, PairBaseThreeAt00600To00606.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00600To00606.indexed_routes⟩,
  ⟨PairBaseThreeAt00606To00652.part, PairBaseThreeAt00606To00652.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00606To00652.indexed_routes⟩,
  ⟨PairBaseThreeAt00652To00654.part, PairBaseThreeAt00652To00654.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00652To00654.indexed_routes⟩,
  ⟨PairBaseThreeAt00654To00655.part, PairBaseThreeAt00654To00655.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00654To00655.indexed_routes⟩,
  ⟨PairBaseThreeAt00655To00658.part, PairBaseThreeAt00655To00658.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00655To00658.indexed_routes⟩,
  ⟨PairBaseThreeAt00658To00661.part, PairBaseThreeAt00658To00661.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00658To00661.indexed_routes⟩,
  ⟨PairBaseThreeAt00661To00663.part, PairBaseThreeAt00661To00663.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00661To00663.indexed_routes⟩]

theorem coveredRowsAt048To060 : PairBaseFourComplete.DispositionBank (RowsAt048To060.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈
      (PairBaseThreeAt00590To00591.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00591To00594.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00594To00596.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00596To00598.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00598To00600.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00600To00606.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00606To00652.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00652To00654.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00654To00655.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00655To00658.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00658To00661.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00661To00663.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      []))))))))))) := by
    simpa only [RowsAt048To060, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00590To00591.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00591To00594.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00594To00596.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00596To00598.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00598To00600.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00600To00606.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00606To00652.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00652To00654.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00654To00655.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00655To00658.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00658To00661.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00661To00663.exact_dispositions (show PairBaseFourComplete.DispositionBank ([] : List (Nat × Rows)) from by intro _ _ missing; exact (List.not_mem_nil missing).elim))))))))))))) member

#print axioms coveredRowsAt048To060

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete
