module

public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks00273To00337
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks00337To00401
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks00401To00465
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks00465To00529
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks00529To00593
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks00593To00657
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks00657To00721
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks00721To00785

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Whole00273To00785

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

def models : List (Nat × Rows) := (((Ranks00273To00337.models ++ Ranks00337To00401.models) ++ (Ranks00401To00465.models ++ Ranks00465To00529.models)) ++ ((Ranks00529To00593.models ++ Ranks00593To00657.models) ++ (Ranks00657To00721.models ++ Ranks00721To00785.models)))

theorem complete_bank : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Ranks00273To00337.indexed_dispositions Ranks00337To00401.indexed_dispositions) (DispositionBank.append Ranks00401To00465.indexed_dispositions Ranks00465To00529.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Ranks00529To00593.indexed_dispositions Ranks00593To00657.indexed_dispositions) (DispositionBank.append Ranks00657To00721.indexed_dispositions Ranks00721To00785.indexed_dispositions)))

theorem count : models.length = 512 := by
  simp only [models, List.length_append, Ranks00273To00337.count, Ranks00337To00401.count, Ranks00401To00465.count, Ranks00465To00529.count, Ranks00529To00593.count, Ranks00593To00657.count, Ranks00657To00721.count, Ranks00721To00785.count, Nat.reduceAdd]

#print axioms complete_bank
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Whole00273To00785
