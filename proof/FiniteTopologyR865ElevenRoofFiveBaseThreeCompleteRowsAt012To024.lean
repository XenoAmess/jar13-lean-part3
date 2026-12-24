module

public import FiniteTopologyR865ElevenRoofFiveOriginalPairBaseThreeComplete
public import FiniteTopologyR865ElevenRoofFivePairBaseFourFirstLoss
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00330To00331
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00331To00332
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00332To00334
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00334To00335
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00335To00338
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00338To00341
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00341To00344
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00344To00347
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00347To00390
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00390To00393
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00393To00394
public import FiniteTopologyR865ElevenRoofFivePairBaseThreeDispositionAt00394To00395

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 50000

def RowsAt012To024 : List RoutedRange := [
  ⟨PairBaseThreeAt00330To00331.part, PairBaseThreeAt00330To00331.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00330To00331.indexed_routes⟩,
  ⟨PairBaseThreeAt00331To00332.part, PairBaseThreeAt00331To00332.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00331To00332.indexed_routes⟩,
  ⟨PairBaseThreeAt00332To00334.part, PairBaseThreeAt00332To00334.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00332To00334.indexed_routes⟩,
  ⟨PairBaseThreeAt00334To00335.part, PairBaseThreeAt00334To00335.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00334To00335.indexed_routes⟩,
  ⟨PairBaseThreeAt00335To00338.part, PairBaseThreeAt00335To00338.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00335To00338.indexed_routes⟩,
  ⟨PairBaseThreeAt00338To00341.part, PairBaseThreeAt00338To00341.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00338To00341.indexed_routes⟩,
  ⟨PairBaseThreeAt00341To00344.part, PairBaseThreeAt00341To00344.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00341To00344.indexed_routes⟩,
  ⟨PairBaseThreeAt00344To00347.part, PairBaseThreeAt00344To00347.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00344To00347.indexed_routes⟩,
  ⟨PairBaseThreeAt00347To00390.part, PairBaseThreeAt00347To00390.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00347To00390.indexed_routes⟩,
  ⟨PairBaseThreeAt00390To00393.part, PairBaseThreeAt00390To00393.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00390To00393.indexed_routes⟩,
  ⟨PairBaseThreeAt00393To00394.part, PairBaseThreeAt00393To00394.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00393To00394.indexed_routes⟩,
  ⟨PairBaseThreeAt00394To00395.part, PairBaseThreeAt00394To00395.indexedLinks.map (fun entry => (entry.1, entry.2.model)), PairBaseThreeAt00394To00395.indexed_routes⟩]

theorem coveredRowsAt012To024 : PairBaseFourComplete.DispositionBank (RowsAt012To024.flatMap RoutedRange.models) := by
  intro index row listed
  have member : (index, row) ∈
      (PairBaseThreeAt00330To00331.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00331To00332.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00332To00334.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00334To00335.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00335To00338.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00338To00341.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00341To00344.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00344To00347.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00347To00390.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00390To00393.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00393To00394.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      ((PairBaseThreeAt00394To00395.indexedLinks.map (fun entry => (entry.1, entry.2.model))) ++
      []))))))))))) := by
    simpa only [RowsAt012To024, List.flatMap_cons, List.flatMap_nil, RoutedRange.models] using listed
  exact (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00330To00331.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00331To00332.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00332To00334.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00334To00335.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00335To00338.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00338To00341.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00341To00344.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00344To00347.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00347To00390.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00390To00393.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00393To00394.exact_dispositions (PairBaseFourComplete.DispositionBank.append FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeDispositionAt00394To00395.exact_dispositions (show PairBaseFourComplete.DispositionBank ([] : List (Nat × Rows)) from by intro _ _ missing; exact (List.not_mem_nil missing).elim))))))))))))) member

#print axioms coveredRowsAt012To024

end FiniteTopology.R865OriginalElevenRoofCovers.PairBaseThreeComplete
