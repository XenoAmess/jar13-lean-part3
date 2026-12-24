module

public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks01297To01361
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks01361To01425
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks01425To01489
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks01489To01553
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks01553To01617
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks01617To01681
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks01681To01745
public import FiniteTopologyR865ElevenRoofFourIndexedChartBankRanks01745To01809

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Whole01297To01809

open Topology
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 20000

def models : List (Nat × Rows) := (((Ranks01297To01361.models ++ Ranks01361To01425.models) ++ (Ranks01425To01489.models ++ Ranks01489To01553.models)) ++ ((Ranks01553To01617.models ++ Ranks01617To01681.models) ++ (Ranks01681To01745.models ++ Ranks01745To01809.models)))

theorem complete_bank : DispositionBank.{u} models := (DispositionBank.append (DispositionBank.append (DispositionBank.append Ranks01297To01361.indexed_dispositions Ranks01361To01425.indexed_dispositions) (DispositionBank.append Ranks01425To01489.indexed_dispositions Ranks01489To01553.indexed_dispositions)) (DispositionBank.append (DispositionBank.append Ranks01553To01617.indexed_dispositions Ranks01617To01681.indexed_dispositions) (DispositionBank.append Ranks01681To01745.indexed_dispositions Ranks01745To01809.indexed_dispositions)))

theorem count : models.length = 512 := by
  simp only [models, List.length_append, Ranks01297To01361.count, Ranks01361To01425.count, Ranks01425To01489.count, Ranks01489To01553.count, Ranks01553To01617.count, Ranks01617To01681.count, Ranks01681To01745.count, Ranks01745To01809.count, Nat.reduceAdd]

#print axioms complete_bank
#print axioms count

end FiniteTopology.R865OriginalElevenRoofFour.IndexedChartBank.Whole01297To01809
