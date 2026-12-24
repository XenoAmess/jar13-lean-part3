module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseThreeComplete
public import FiniteTopologyR865ElevenRoofFivePairBaseFourFirstLoss
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01111To01116
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01116To01172
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01172To01175
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01175To01180
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01180To01236
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01236To01239
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01239To01243
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01243To01300
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01300To01304
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01304To01309
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01309To01367
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt01367To01370

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def RowsAt108To120 : List RoutedRange := [
  ⟨PairBaseThreeAt01111To01116.part, PairBaseThreeAt01111To01116.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01111To01116.indexed_routes⟩,
  ⟨PairBaseThreeAt01116To01172.part, PairBaseThreeAt01116To01172.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01116To01172.indexed_routes⟩,
  ⟨PairBaseThreeAt01172To01175.part, PairBaseThreeAt01172To01175.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01172To01175.indexed_routes⟩,
  ⟨PairBaseThreeAt01175To01180.part, PairBaseThreeAt01175To01180.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01175To01180.indexed_routes⟩,
  ⟨PairBaseThreeAt01180To01236.part, PairBaseThreeAt01180To01236.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01180To01236.indexed_routes⟩,
  ⟨PairBaseThreeAt01236To01239.part, PairBaseThreeAt01236To01239.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01236To01239.indexed_routes⟩,
  ⟨PairBaseThreeAt01239To01243.part, PairBaseThreeAt01239To01243.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01239To01243.indexed_routes⟩,
  ⟨PairBaseThreeAt01243To01300.part, PairBaseThreeAt01243To01300.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01243To01300.indexed_routes⟩,
  ⟨PairBaseThreeAt01300To01304.part, PairBaseThreeAt01300To01304.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01300To01304.indexed_routes⟩,
  ⟨PairBaseThreeAt01304To01309.part, PairBaseThreeAt01304To01309.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01304To01309.indexed_routes⟩,
  ⟨PairBaseThreeAt01309To01367.part, PairBaseThreeAt01309To01367.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01309To01367.indexed_routes⟩,
  ⟨PairBaseThreeAt01367To01370.part, PairBaseThreeAt01367To01370.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt01367To01370.indexed_routes⟩]

theorem coveredRowsAt108To120 : PairBaseFourComplete.DispositionBank (RowsAt108To120.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈
      (PairBaseThreeAt01111To01116.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt01116To01172.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt01172To01175.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt01175To01180.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt01180To01236.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt01236To01239.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt01239To01243.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt01243To01300.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt01300To01304.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt01304To01309.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt01309To01367.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt01367To01370.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      []))))))))))) := by
    simpa only [RowsAt108To120, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01111To01116.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01116To01172.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01172To01175.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01175To01180.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01180To01236.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01236To01239.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01239To01243.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01243To01300.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01300To01304.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01304To01309.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01309To01367.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt01367To01370.exact_dispositions (show PairBaseFourComplete.DispositionBank ([] : List (Nat × Rows)) from by intro _ _ missing; exact (List.not_mem_nil missing).elim))))))))))))) member

#print axioms coveredRowsAt108To120

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete
