module

public import FiniteTopologyR865ElevenRoofFourIndexedChartBankWhole00001To00017
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankWhole00017To00273
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankWhole00273To00785
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankWhole00785To01297
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankWhole01297To01809
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankWhole01809To02321
public import FiniteTopologyR865FourRoofIndexedOriginalPilotAndSparseCovers
public import FiniteTopologyR865FourRoofOriginalRankedCover02321To02487
public import FiniteTopologyR865FourRoofOriginalRankedCover02487To02494
public import FiniteTopologyR865FourRoofOriginalRankedCover02494To02833
public import FiniteTopologyR865FourRoofOriginalRankedCover02833To03345

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace ChartBank3356

def models : List (Nat × Rows) := (((IndexedChartBank.Whole00001To00017.models ++ IndexedChartBank.Whole00017To00273.models) ++ (IndexedChartBank.Whole00273To00785.models ++ (IndexedChartBank.Whole00785To01297.models ++ IndexedChartBank.Whole01297To01809.models))) ++ ((IndexedChartBank.Whole01809To02321.models ++ (IndexedPilotAndSparseCovers.models ++ RankedCover02321To02487.models)) ++ (RankedCover02487To02494.models ++ (RankedCover02494To02833.models ++ RankedCover02833To03345.models))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append IndexedChartBank.Whole00001To00017.complete_bank IndexedChartBank.Whole00017To00273.complete_bank) (DispositionBank.append IndexedChartBank.Whole00273To00785.complete_bank (DispositionBank.append IndexedChartBank.Whole00785To01297.complete_bank IndexedChartBank.Whole01297To01809.complete_bank))) (DispositionBank.append (DispositionBank.append IndexedChartBank.Whole01809To02321.complete_bank (DispositionBank.append IndexedPilotAndSparseCovers.complete_pilot_and_sparse_bank RankedCover02321To02487.complete)) (DispositionBank.append RankedCover02487To02494.complete (DispositionBank.append RankedCover02494To02833.complete RankedCover02833To03345.complete))))

theorem count : models.length = 3356 := by
  simp only [models, List.length_append, IndexedChartBank.Whole00001To00017.count, IndexedChartBank.Whole00017To00273.count, IndexedChartBank.Whole00273To00785.count, IndexedChartBank.Whole00785To01297.count, IndexedChartBank.Whole01297To01809.count, IndexedChartBank.Whole01809To02321.count, IndexedPilotAndSparseCovers.count, RankedCover02321To02487.count, RankedCover02487To02494.count, RankedCover02494To02833.count, RankedCover02833To03345.count, Nat.reduceAdd]

#print axioms complete
#print axioms count
end ChartBank3356

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
