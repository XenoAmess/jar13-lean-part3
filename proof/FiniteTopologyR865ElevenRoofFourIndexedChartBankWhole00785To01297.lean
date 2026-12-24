module

public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks00785To00849
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks00849To00913
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks00913To00977
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks00977To01041
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks01041To01105
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks01105To01169
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks01169To01233
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks01233To01297

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Whole00785To01297

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

def models : List (Nat × Rows) := (((Ranks00785To00849.models ++ Ranks00849To00913.models) ++ (Ranks00913To00977.models ++ Ranks00977To01041.models)) ++ ((Ranks01041To01105.models ++ Ranks01105To01169.models) ++ (Ranks01169To01233.models ++ Ranks01233To01297.models)))

theorem complete_bank : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Ranks00785To00849.indexed_dispositions Ranks00849To00913.indexed_dispositions) (DispositionBank.append Ranks00913To00977.indexed_dispositions Ranks00977To01041.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Ranks01041To01105.indexed_dispositions Ranks01105To01169.indexed_dispositions) (DispositionBank.append Ranks01169To01233.indexed_dispositions Ranks01233To01297.indexed_dispositions)))

theorem count : models.length = 512 := by
  simp only [models, List.length_append, Ranks00785To00849.count, Ranks00849To00913.count, Ranks00913To00977.count, Ranks00977To01041.count, Ranks01041To01105.count, Ranks01105To01169.count, Ranks01169To01233.count, Ranks01233To01297.count, Nat.reduceAdd]

#print axioms complete_bank
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Whole00785To01297
