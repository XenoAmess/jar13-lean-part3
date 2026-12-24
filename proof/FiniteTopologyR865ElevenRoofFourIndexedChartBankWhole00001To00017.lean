module

public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks00001To00017

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Whole00001To00017

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

def models : List (Nat × Rows) := Ranks00001To00017.models

theorem complete_bank : DispositionBank.{u} models := Ranks00001To00017.indexed_dispositions

theorem count : models.length = 16 := by
  simp only [models, List.length_append, Ranks00001To00017.count, Nat.reduceAdd]

#print axioms complete_bank
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Whole00001To00017
