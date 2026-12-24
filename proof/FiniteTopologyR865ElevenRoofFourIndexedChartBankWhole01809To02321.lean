module

public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks01809To01873
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks01873To01937
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks01937To02001
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks02001To02065
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks02065To02129
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks02129To02193
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks02193To02257
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks02257To02321

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Whole01809To02321

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

def models : List (Nat × Rows) := (((Ranks01809To01873.models ++ Ranks01873To01937.models) ++ (Ranks01937To02001.models ++ Ranks02001To02065.models)) ++ ((Ranks02065To02129.models ++ Ranks02129To02193.models) ++ (Ranks02193To02257.models ++ Ranks02257To02321.models)))

theorem complete_bank : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Ranks01809To01873.indexed_dispositions Ranks01873To01937.indexed_dispositions) (DispositionBank.append Ranks01937To02001.indexed_dispositions Ranks02001To02065.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Ranks02065To02129.indexed_dispositions Ranks02129To02193.indexed_dispositions) (DispositionBank.append Ranks02193To02257.indexed_dispositions Ranks02257To02321.indexed_dispositions)))

theorem count : models.length = 512 := by
  simp only [models, List.length_append, Ranks01809To01873.count, Ranks01873To01937.count, Ranks01937To02001.count, Ranks02001To02065.count, Ranks02065To02129.count, Ranks02129To02193.count, Ranks02193To02257.count, Ranks02257To02321.count, Nat.reduceAdd]

#print axioms complete_bank
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Whole01809To02321
