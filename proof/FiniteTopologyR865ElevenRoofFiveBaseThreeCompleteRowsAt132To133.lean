module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseThreeComplete
public import FiniteTopologyR865ElevenRoofFivePairBaseFourFirstLoss
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01951To04096

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def RowsAt132To133 : List RoutedRange := [
  ⟨PairBaseThreeAt01951To04096.part, PairBaseThreeAt01951To04096.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01951To04096.indexed_routes⟩]

theorem coveredRowsAt132To133 : PairBaseFourComplete.DispositionBank (RowsAt132To133.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈
      (PairBaseThreeAt01951To04096.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      [] := by
    simpa only [RowsAt132To133, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01951To04096.exact_dispositions (show PairBaseFourComplete.DispositionBank ([] : List (Nat × Rows)) from by intro _ _ missing; exact (List.not_mem_nil missing).elim)) member

#print axioms coveredRowsAt132To133

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete
