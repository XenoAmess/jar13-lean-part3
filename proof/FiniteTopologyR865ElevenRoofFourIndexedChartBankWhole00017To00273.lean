module

public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks00017To00081
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks00081To00145
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks00145To00209
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks00209To00273

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Whole00017To00273

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

def models : List (Nat × Rows) := ((Ranks00017To00081.models ++ Ranks00081To00145.models) ++ (Ranks00145To00209.models ++ Ranks00209To00273.models))

theorem complete_bank : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append Ranks00017To00081.indexed_dispositions Ranks00081To00145.indexed_dispositions) (DispositionBank.append Ranks00145To00209.indexed_dispositions Ranks00209To00273.indexed_dispositions))

theorem count : models.length = 256 := by
  simp only [models, List.length_append, Ranks00017To00081.count, Ranks00081To00145.count, Ranks00145To00209.count, Ranks00209To00273.count, Nat.reduceAdd]

#print axioms complete_bank
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Whole00017To00273
