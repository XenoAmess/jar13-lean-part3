module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13203To13215
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13215To13227
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13227To13239
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13239To13251
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13251To13263
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13263To13275
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13275To13287
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13287To13299
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13299To13311
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13311To13323
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13323To13335
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13335To13347
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13347To13359
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13359To13371
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13371To13383
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13383To13395
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13395To13407
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13407To13419
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13419To13431
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13431To13443
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13443To13455
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13455To13467
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13467To13479
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13479To13491
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13491To13503
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13503To13515
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13515To13527
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13527To13539
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13539To13551
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13551To13563
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13563To13575
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13575To13587
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13587To13599
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13599To13611
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13611To13623
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13623To13635
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13635To13647
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13647To13659
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13659To13671
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13671To13683
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13683To13695
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13695To13707
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt13707To13715

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover13203To13715

namespace Group000

def models : List (Nat × Rows) := [(4386, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13203.rows), (14810, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13204.rows), (6155, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13205.rows), (6208, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13206.rows), (3795, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13207.rows), (4554, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13208.rows), (9776, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13209.rows), (5296, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13210.rows), (6008, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13211.rows), (10827, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13212.rows), (5816, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13213.rows), (17397, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13214.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13203.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13204.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13205.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13206.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13207.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13208.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13209.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13210.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13211.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13212.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13213.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13214.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(17419, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13215.rows), (13280, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13216.rows), (3460, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13217.rows), (9801, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13218.rows), (2698, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13219.rows), (3447, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13220.rows), (17312, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13221.rows), (13276, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13222.rows), (2729, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13223.rows), (4730, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13224.rows), (7067, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13225.rows), (7352, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13226.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13215.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13216.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13217.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13218.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13219.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13220.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13221.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13222.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13223.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13224.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13225.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13226.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(9559, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13227.rows), (10881, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13228.rows), (15978, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13229.rows), (6511, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13230.rows), (7604, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13231.rows), (12178, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13232.rows), (12563, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13233.rows), (12999, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13234.rows), (12038, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13235.rows), (12065, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13236.rows), (12231, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13237.rows), (12245, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13238.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13227.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13228.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13229.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13230.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13231.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13232.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13233.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13234.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13235.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13236.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13237.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13238.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(12303, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13239.rows), (12606, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13240.rows), (3653, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13241.rows), (5299, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13242.rows), (13256, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13243.rows), (5344, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13244.rows), (5495, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13245.rows), (9896, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13246.rows), (9900, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13247.rows), (10033, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13248.rows), (7222, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13249.rows), (7233, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13250.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13239.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13240.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13241.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13242.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13243.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13244.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13245.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13246.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13247.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13248.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13249.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13250.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(10802, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13251.rows), (15916, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13252.rows), (6784, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13253.rows), (7514, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13254.rows), (7648, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13255.rows), (12142, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13256.rows), (12163, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13257.rows), (12474, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13258.rows), (18228, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13259.rows), (18243, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13260.rows), (12346, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13261.rows), (12403, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13262.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13251.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13252.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13253.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13254.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13255.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13256.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13257.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13258.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13259.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13260.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13261.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13262.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(13600, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13263.rows), (13932, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13264.rows), (13983, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13265.rows), (10393, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13266.rows), (8706, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13267.rows), (9290, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13268.rows), (8780, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13269.rows), (17243, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13270.rows), (7180, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13271.rows), (7360, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13272.rows), (7370, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13273.rows), (10637, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13274.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13263.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13264.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13265.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13266.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13267.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13268.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13269.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13270.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13271.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13272.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13273.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13274.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(13237, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13275.rows), (17187, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13276.rows), (1770, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13277.rows), (6684, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13278.rows), (6932, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13279.rows), (6938, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13280.rows), (6948, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13281.rows), (15134, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13282.rows), (15968, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13283.rows), (15992, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13284.rows), (18556, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13285.rows), (16154, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13286.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13275.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13276.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13277.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13278.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13279.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13280.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13281.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13282.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13283.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13284.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13285.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13286.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(10693, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13287.rows), (18039, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13288.rows), (16102, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13289.rows), (2716, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13290.rows), (3139, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13291.rows), (3483, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13292.rows), (4161, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13293.rows), (4359, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13294.rows), (4374, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13295.rows), (8634, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13296.rows), (8641, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13297.rows), (8783, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13298.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13287.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13288.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13289.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13290.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13291.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13292.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13293.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13294.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13295.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13296.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13297.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13298.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(8795, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13299.rows), (10725, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13300.rows), (13204, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13301.rows), (4959, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13302.rows), (7198, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13303.rows), (7324, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13304.rows), (7463, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13305.rows), (13193, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13306.rows), (10727, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13307.rows), (10745, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13308.rows), (15432, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13309.rows), (15447, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13310.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13299.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13300.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13301.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13302.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13303.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13304.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13305.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13306.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13307.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13308.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13309.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13310.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(15460, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13311.rows), (17425, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13312.rows), (6753, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13313.rows), (6759, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13314.rows), (6834, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13315.rows), (6885, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13316.rows), (6888, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13317.rows), (6889, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13318.rows), (7597, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13319.rows), (7763, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13320.rows), (7794, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13321.rows), (7934, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13322.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13311.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13312.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13313.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13314.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13315.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13316.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13317.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13318.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13319.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13320.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13321.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13322.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(7950, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13323.rows), (11044, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13324.rows), (15471, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13325.rows), (15476, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13326.rows), (7620, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13327.rows), (11066, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13328.rows), (9415, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13329.rows), (11062, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13330.rows), (3657, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13331.rows), (3484, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13332.rows), (3866, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13333.rows), (4388, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13334.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13323.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13324.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13325.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13326.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13327.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13328.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13329.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13330.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13331.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13332.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13333.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13334.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(4393, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13335.rows), (7882, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13336.rows), (17146, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13337.rows), (11444, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13338.rows), (13519, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13339.rows), (3479, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13340.rows), (3660, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13341.rows), (9357, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13342.rows), (2927, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13343.rows), (3477, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13344.rows), (4142, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13345.rows), (2710, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13346.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13335.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13336.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13337.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13338.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13339.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13340.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13341.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13342.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13343.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13344.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13345.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13346.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(2714, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13347.rows), (2734, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13348.rows), (17150, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13349.rows), (4641, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13350.rows), (4659, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13351.rows), (4660, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13352.rows), (5549, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13353.rows), (7083, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13354.rows), (7179, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13355.rows), (7464, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13356.rows), (10586, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13357.rows), (10706, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13358.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13347.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13348.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13349.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13350.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13351.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13352.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13353.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13354.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13355.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13356.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13357.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13358.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(11182, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13359.rows), (11222, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13360.rows), (11374, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13361.rows), (11426, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13362.rows), (13356, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13363.rows), (17448, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13364.rows), (6501, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13365.rows), (6515, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13366.rows), (6779, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13367.rows), (7057, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13368.rows), (7795, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13369.rows), (7813, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13370.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13359.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13360.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13361.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13362.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13363.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13364.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13365.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13366.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13367.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13368.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13369.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13370.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(11134, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13371.rows), (11298, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13372.rows), (11468, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13373.rows), (12944, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13374.rows), (13777, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13375.rows), (17271, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13376.rows), (17350, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13377.rows), (7919, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13378.rows), (7944, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13379.rows), (3800, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13380.rows), (4065, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13381.rows), (4295, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13382.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13371.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13372.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13373.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13374.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13375.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13376.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13377.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13378.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13379.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13380.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13381.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13382.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(4562, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13383.rows), (4460, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13384.rows), (13235, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13385.rows), (5956, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13386.rows), (4308, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13387.rows), (4595, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13388.rows), (5502, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13389.rows), (5834, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13390.rows), (4085, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13391.rows), (9472, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13392.rows), (3851, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13393.rows), (7047, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13394.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13383.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13384.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13385.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13386.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13387.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13388.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13389.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13390.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13391.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13392.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13393.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13394.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(7072, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13395.rows), (7357, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13396.rows), (13253, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13397.rows), (6495, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13398.rows), (6683, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13399.rows), (13335, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13400.rows), (13996, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13401.rows), (14498, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13402.rows), (18974, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13403.rows), (4240, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13404.rows), (4307, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13405.rows), (4596, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13406.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13395.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13396.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13397.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13398.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13399.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13400.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13401.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13402.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13403.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13404.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13405.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13406.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(5239, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13407.rows), (5250, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13408.rows), (5345, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13409.rows), (5489, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13410.rows), (5644, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13411.rows), (5870, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13412.rows), (2920, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13413.rows), (8406, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13414.rows), (8607, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13415.rows), (13328, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13416.rows), (13408, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13417.rows), (13414, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13418.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13407.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13408.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13409.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13410.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13411.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13412.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13413.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13414.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13415.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13416.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13417.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13418.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(2910, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13419.rows), (2914, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13420.rows), (3285, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13421.rows), (8530, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13422.rows), (18549, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13423.rows), (18558, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13424.rows), (5112, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13425.rows), (5181, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13426.rows), (5557, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13427.rows), (5565, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13428.rows), (5887, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13429.rows), (7021, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13430.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13419.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13420.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13421.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13422.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13423.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13424.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13425.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13426.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13427.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13428.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13429.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13430.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(7150, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13431.rows), (7210, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13432.rows), (7221, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13433.rows), (11370, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13434.rows), (14898, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13435.rows), (17348, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13436.rows), (17938, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13437.rows), (10430, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13438.rows), (17224, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13439.rows), (17568, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13440.rows), (17639, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13441.rows), (18099, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13442.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13431.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13432.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13433.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13434.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13435.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13436.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13437.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13438.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13439.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13440.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13441.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13442.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(4654, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13443.rows), (5257, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13444.rows), (6575, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13445.rows), (6792, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13446.rows), (7557, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13447.rows), (11146, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13448.rows), (11902, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13449.rows), (12730, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13450.rows), (12744, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13451.rows), (13645, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13452.rows), (11864, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13453.rows), (11919, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13454.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13443.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13444.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13445.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13446.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13447.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13448.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13449.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13450.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13451.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13452.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13453.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13454.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(11961, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13455.rows), (12012, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13456.rows), (12048, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13457.rows), (13580, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13458.rows), (4351, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13459.rows), (5957, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13460.rows), (5373, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13461.rows), (5736, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13462.rows), (6048, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13463.rows), (10457, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13464.rows), (14730, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13465.rows), (14917, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13466.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13455.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13456.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13457.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13458.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13459.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13460.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13461.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13462.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13463.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13464.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13465.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13466.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(10534, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13467.rows), (15482, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13468.rows), (9752, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13469.rows), (9915, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13470.rows), (8407, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13471.rows), (8611, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13472.rows), (17253, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13473.rows), (9555, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13474.rows), (2637, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13475.rows), (18641, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13476.rows), (7158, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13477.rows), (9710, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13478.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13467.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13468.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13469.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13470.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13471.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13472.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13473.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13474.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13475.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13476.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13477.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13478.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(9969, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13479.rows), (10029, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13480.rows), (10631, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13481.rows), (10792, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13482.rows), (11185, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13483.rows), (17282, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13484.rows), (17988, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13485.rows), (10507, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13486.rows), (5541, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13487.rows), (6398, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13488.rows), (6399, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13489.rows), (6555, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13490.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13479.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13480.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13481.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13482.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13483.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13484.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13485.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13486.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13487.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13488.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13489.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13490.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(6568, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13491.rows), (7583, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13492.rows), (12465, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13493.rows), (12792, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13494.rows), (12205, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13495.rows), (12397, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13496.rows), (13703, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13497.rows), (3912, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13498.rows), (3903, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13499.rows), (5292, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13500.rows), (5338, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13501.rows), (13452, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13502.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13491.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13492.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13493.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13494.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13495.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13496.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13497.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13498.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13499.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13500.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13501.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13502.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(10028, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13503.rows), (10566, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13504.rows), (3659, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13505.rows), (3669, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13506.rows), (3869, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13507.rows), (3608, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13508.rows), (11376, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13509.rows), (11432, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13510.rows), (4357, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13511.rows), (8688, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13512.rows), (8803, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13513.rows), (11294, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13514.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13503.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13504.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13505.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13506.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13507.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13508.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13509.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13510.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13511.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13512.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13513.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13514.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(7817, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13515.rows), (2608, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13516.rows), (2826, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13517.rows), (2858, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13518.rows), (3672, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13519.rows), (4373, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13520.rows), (13525, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13521.rows), (17307, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13522.rows), (13523, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13523.rows), (5771, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13524.rows), (5885, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13525.rows), (13860, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13526.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13515.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13516.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13517.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13518.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13519.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13520.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13521.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13522.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13523.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13524.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13525.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13526.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(13904, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13527.rows), (13959, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13528.rows), (13999, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13529.rows), (14038, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13530.rows), (5700, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13531.rows), (11068, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13532.rows), (11301, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13533.rows), (12550, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13534.rows), (12553, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13535.rows), (12558, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13536.rows), (13880, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13537.rows), (14033, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13538.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13527.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13528.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13529.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13530.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13531.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13532.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13533.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13534.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13535.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13536.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13537.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13538.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(13949, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13539.rows), (13993, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13540.rows), (8345, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13541.rows), (4961, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13542.rows), (5096, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13543.rows), (5178, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13544.rows), (6796, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13545.rows), (7309, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13546.rows), (6989, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13547.rows), (11231, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13548.rows), (9799, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13549.rows), (2587, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13550.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13539.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13540.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13541.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13542.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13543.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13544.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13545.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13546.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13547.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13548.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13549.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13550.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(3935, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13551.rows), (9468, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13552.rows), (11031, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13553.rows), (11118, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13554.rows), (11119, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13555.rows), (17285, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13556.rows), (2574, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13557.rows), (10500, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13558.rows), (9351, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13559.rows), (17193, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13560.rows), (17394, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13561.rows), (17412, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13562.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13551.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13552.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13553.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13554.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13555.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13556.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13557.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13558.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13559.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13560.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13561.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13562.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(11380, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13563.rows), (6443, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13564.rows), (13292, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13565.rows), (13189, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13566.rows), (9878, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13567.rows), (9902, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13568.rows), (15982, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13569.rows), (17304, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13570.rows), (10474, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13571.rows), (13050, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13572.rows), (13259, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13573.rows), (13484, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13574.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13563.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13564.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13565.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13566.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13567.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13568.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13569.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13570.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13571.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13572.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13573.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13574.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(17981, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13575.rows), (17421, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13576.rows), (12930, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13577.rows), (13045, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13578.rows), (3466, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13579.rows), (3864, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13580.rows), (4028, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13581.rows), (3559, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13582.rows), (4224, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13583.rows), (10037, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13584.rows), (14863, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13585.rows), (5589, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13586.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13575.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13576.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13577.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13578.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13579.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13580.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13581.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13582.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13583.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13584.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13585.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13586.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(7257, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13587.rows), (7417, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13588.rows), (7487, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13589.rows), (7545, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13590.rows), (7704, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13591.rows), (12980, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13592.rows), (13054, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13593.rows), (10308, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13594.rows), (5009, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13595.rows), (5444, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13596.rows), (7956, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13597.rows), (8080, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13598.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13587.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13588.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13589.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13590.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13591.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13592.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13593.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13594.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13595.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13596.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13597.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13598.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(12569, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13599.rows), (12908, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13600.rows), (12982, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13601.rows), (13017, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13602.rows), (13059, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13603.rows), (15580, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13604.rows), (7730, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13605.rows), (8072, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13606.rows), (12251, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13607.rows), (12970, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13608.rows), (3582, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13609.rows), (7353, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13610.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13599.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13600.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13601.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13602.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13603.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13604.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13605.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13606.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13607.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13608.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13609.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13610.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(7591, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13611.rows), (13137, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13612.rows), (9977, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13613.rows), (17194, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13614.rows), (10705, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13615.rows), (15994, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13616.rows), (17190, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13617.rows), (6459, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13618.rows), (8612, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13619.rows), (7049, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13620.rows), (7168, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13621.rows), (7169, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13622.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13611.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13612.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13613.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13614.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13615.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13616.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13617.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13618.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13619.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13620.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13621.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13622.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(7170, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13623.rows), (10640, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13624.rows), (17303, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13625.rows), (6082, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13626.rows), (6417, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13627.rows), (6420, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13628.rows), (12133, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13629.rows), (13567, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13630.rows), (17682, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13631.rows), (3258, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13632.rows), (9467, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13633.rows), (15864, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13634.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13623.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13624.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13625.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13626.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13627.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13628.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13629.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13630.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13631.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13632.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13633.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13634.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(9338, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13635.rows), (6556, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13636.rows), (6610, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13637.rows), (13508, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13638.rows), (9388, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13639.rows), (9898, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13640.rows), (2757, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13641.rows), (8498, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13642.rows), (8564, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13643.rows), (8565, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13644.rows), (8647, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13645.rows), (17259, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13646.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13635.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13636.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13637.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13638.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13639.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13640.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13641.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13642.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13643.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13644.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13645.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13646.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(9259, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13647.rows), (9261, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13648.rows), (10026, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13649.rows), (4330, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13650.rows), (8576, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13651.rows), (8602, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13652.rows), (8666, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13653.rows), (8675, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13654.rows), (8703, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13655.rows), (11421, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13656.rows), (4653, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13657.rows), (5559, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13658.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13647.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13648.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13649.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13650.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13651.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13652.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13653.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13654.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13655.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13656.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13657.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13658.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(5893, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13659.rows), (7082, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13660.rows), (7087, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13661.rows), (7256, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13662.rows), (7450, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13663.rows), (7479, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13664.rows), (7530, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13665.rows), (7705, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13666.rows), (8187, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13667.rows), (10617, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13668.rows), (10618, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13669.rows), (11427, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13670.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13659.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13660.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13661.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13662.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13663.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13664.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13665.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13666.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13667.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13668.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13669.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13670.first_cover

end Group038

namespace Group039

def models : List (Nat × Rows) := [(12915, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13671.rows), (15753, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13672.rows), (17966, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13673.rows), (8471, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13674.rows), (8499, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13675.rows), (8704, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13676.rows), (10781, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13677.rows), (17689, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13678.rows), (18446, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13679.rows), (4777, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13680.rows), (6431, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13681.rows), (6526, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13682.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13671.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13672.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13673.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13674.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13675.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13676.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13677.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13678.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13679.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13680.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13681.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13682.first_cover

end Group039

namespace Group040

def models : List (Nat × Rows) := [(6950, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13683.rows), (6952, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13684.rows), (7108, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13685.rows), (7406, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13686.rows), (7610, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13687.rows), (7777, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13688.rows), (7930, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13689.rows), (7931, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13690.rows), (11500, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13691.rows), (12193, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13692.rows), (12200, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13693.rows), (12325, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13694.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13683.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13684.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13685.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13686.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13687.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13688.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13689.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13690.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13691.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13692.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13693.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13694.first_cover

end Group040

namespace Group041

def models : List (Nat × Rows) := [(12327, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13695.rows), (12383, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13696.rows), (12425, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13697.rows), (12488, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13698.rows), (12503, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13699.rows), (12508, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13700.rows), (12532, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13701.rows), (12535, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13702.rows), (12962, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13703.rows), (13031, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13704.rows), (13034, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13705.rows), (17445, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13706.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13695.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13696.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13697.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13698.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13699.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13700.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13701.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13702.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13703.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13704.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13705.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13706.first_cover

end Group041

namespace Group042

def models : List (Nat × Rows) := [(17532, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13707.rows), (4120, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13708.rows), (8743, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13709.rows), (12227, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13710.rows), (12236, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13711.rows), (12334, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13712.rows), (12386, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13713.rows), (12427, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13714.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13707.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13708.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13709.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13710.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13711.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13712.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13713.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart13714.first_cover

end Group042

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models)))) ++ (((Group010.models ++ Group011.models) ++ (Group012.models ++ (Group013.models ++ Group014.models))) ++ ((Group015.models ++ (Group016.models ++ Group017.models)) ++ (Group018.models ++ (Group019.models ++ Group020.models))))) ++ ((((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models))) ++ ((Group026.models ++ (Group027.models ++ Group028.models)) ++ (Group029.models ++ (Group030.models ++ Group031.models)))) ++ (((Group032.models ++ Group033.models) ++ (Group034.models ++ (Group035.models ++ Group036.models))) ++ ((Group037.models ++ (Group038.models ++ Group039.models)) ++ (Group040.models ++ (Group041.models ++ Group042.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions (DispositionBank.append Group013.dispositions Group014.dispositions))) (DispositionBank.append (DispositionBank.append Group015.dispositions (DispositionBank.append Group016.dispositions Group017.dispositions)) (DispositionBank.append Group018.dispositions (DispositionBank.append Group019.dispositions Group020.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions))) (DispositionBank.append (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)) (DispositionBank.append Group029.dispositions (DispositionBank.append Group030.dispositions Group031.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group032.dispositions Group033.dispositions) (DispositionBank.append Group034.dispositions (DispositionBank.append Group035.dispositions Group036.dispositions))) (DispositionBank.append (DispositionBank.append Group037.dispositions (DispositionBank.append Group038.dispositions Group039.dispositions)) (DispositionBank.append Group040.dispositions (DispositionBank.append Group041.dispositions Group042.dispositions))))))

theorem count : models.length = 512 := rfl

#print axioms complete
#print axioms count
end RankedCover13203To13715

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
