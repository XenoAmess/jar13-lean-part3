module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseThreeComplete
public import FiniteTopologyR865ElevenRoofFivePairBaseFourFirstLoss
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00000To00199
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00199To00202
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00202To00204
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00204To00205
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00205To00206
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00206To00207
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00207To00210
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00210To00214
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00214To00217
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00217To00222
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00222To00327
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00327To00330

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def RowsAt000To012 : List RoutedRange := [
  ⟨PairBaseThreeAt00000To00199.part, PairBaseThreeAt00000To00199.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00000To00199.indexed_routes⟩,
  ⟨PairBaseThreeAt00199To00202.part, PairBaseThreeAt00199To00202.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00199To00202.indexed_routes⟩,
  ⟨PairBaseThreeAt00202To00204.part, PairBaseThreeAt00202To00204.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00202To00204.indexed_routes⟩,
  ⟨PairBaseThreeAt00204To00205.part, PairBaseThreeAt00204To00205.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00204To00205.indexed_routes⟩,
  ⟨PairBaseThreeAt00205To00206.part, PairBaseThreeAt00205To00206.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00205To00206.indexed_routes⟩,
  ⟨PairBaseThreeAt00206To00207.part, PairBaseThreeAt00206To00207.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00206To00207.indexed_routes⟩,
  ⟨PairBaseThreeAt00207To00210.part, PairBaseThreeAt00207To00210.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00207To00210.indexed_routes⟩,
  ⟨PairBaseThreeAt00210To00214.part, PairBaseThreeAt00210To00214.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00210To00214.indexed_routes⟩,
  ⟨PairBaseThreeAt00214To00217.part, PairBaseThreeAt00214To00217.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00214To00217.indexed_routes⟩,
  ⟨PairBaseThreeAt00217To00222.part, PairBaseThreeAt00217To00222.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00217To00222.indexed_routes⟩,
  ⟨PairBaseThreeAt00222To00327.part, PairBaseThreeAt00222To00327.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00222To00327.indexed_routes⟩,
  ⟨PairBaseThreeAt00327To00330.part, PairBaseThreeAt00327To00330.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00327To00330.indexed_routes⟩]

theorem coveredRowsAt000To012 : PairBaseFourComplete.DispositionBank (RowsAt000To012.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈
      (PairBaseThreeAt00000To00199.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00199To00202.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00202To00204.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00204To00205.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00205To00206.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00206To00207.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00207To00210.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00210To00214.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00214To00217.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00217To00222.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00222To00327.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00327To00330.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      []))))))))))) := by
    simpa only [RowsAt000To012, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00000To00199.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00199To00202.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00202To00204.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00204To00205.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00205To00206.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00206To00207.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00207To00210.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00210To00214.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00214To00217.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00217To00222.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00222To00327.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00327To00330.exact_dispositions (show PairBaseFourComplete.DispositionBank ([] : List (Nat × Rows)) from by intro _ _ missing; exact (List.not_mem_nil missing).elim))))))))))))) member

#print axioms coveredRowsAt000To012

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete
