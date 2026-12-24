module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14227To14239
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14239To14251
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14251To14263
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14263To14275
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14275To14287
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14287To14299
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14299To14311
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14311To14323
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14323To14335
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14335To14347
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14347To14359
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14359To14371
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14371To14383
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14383To14395
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14395To14407
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14407To14419
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14419To14431
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14431To14443
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14443To14455
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14455To14467
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14467To14479
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14479To14491
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14491To14503
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14503To14515
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14515To14527
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14527To14539
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14539To14551
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14551To14563
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14563To14575
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14575To14587
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14587To14599
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14599To14611
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14611To14623
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14623To14635
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14635To14647
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14647To14659
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14659To14671
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14671To14683
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14683To14695
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14695To14707
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14707To14719
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14719To14731
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt14731To14739

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover14227To14739

namespace Group000

def models : List (Nat × Rows) := [(8808, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14227.rows), (10950, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14228.rows), (11065, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14229.rows), (15480, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14230.rows), (2708, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14231.rows), (3288, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14232.rows), (5176, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14233.rows), (5399, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14234.rows), (5404, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14235.rows), (5422, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14236.rows), (5423, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14237.rows), (5556, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14238.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14227.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14228.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14229.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14230.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14231.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14232.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14233.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14234.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14235.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14236.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14237.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14238.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(10634, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14239.rows), (11232, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14240.rows), (7227, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14241.rows), (18445, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14242.rows), (12398, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14243.rows), (12438, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14244.rows), (9469, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14245.rows), (8693, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14246.rows), (6396, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14247.rows), (7520, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14248.rows), (16500, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14249.rows), (16591, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14250.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14239.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14240.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14241.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14242.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14243.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14244.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14245.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14246.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14247.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14248.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14249.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14250.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(12259, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14251.rows), (7445, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14252.rows), (7448, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14253.rows), (15955, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14254.rows), (12345, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14255.rows), (8398, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14256.rows), (5170, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14257.rows), (14780, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14258.rows), (5041, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14259.rows), (6794, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14260.rows), (7945, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14261.rows), (6471, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14262.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14251.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14252.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14253.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14254.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14255.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14256.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14257.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14258.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14259.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14260.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14261.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14262.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(8302, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14263.rows), (11861, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14264.rows), (9466, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14265.rows), (10642, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14266.rows), (10644, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14267.rows), (2533, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14268.rows), (2605, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14269.rows), (2658, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14270.rows), (10475, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14271.rows), (15906, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14272.rows), (10763, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14273.rows), (14843, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14274.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14263.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14264.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14265.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14266.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14267.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14268.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14269.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14270.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14271.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14272.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14273.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14274.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(10428, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14275.rows), (10511, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14276.rows), (18233, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14277.rows), (12711, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14278.rows), (14112, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14279.rows), (17590, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14280.rows), (7043, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14281.rows), (7166, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14282.rows), (9871, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14283.rows), (9992, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14284.rows), (8409, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14285.rows), (13359, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14286.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14275.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14276.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14277.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14278.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14279.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14280.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14281.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14282.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14283.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14284.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14285.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14286.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(13374, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14287.rows), (18657, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14288.rows), (10521, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14289.rows), (10638, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14290.rows), (13390, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14291.rows), (13485, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14292.rows), (10786, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14293.rows), (11142, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14294.rows), (11153, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14295.rows), (11304, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14296.rows), (11308, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14297.rows), (11441, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14298.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14287.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14288.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14289.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14290.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14291.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14292.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14293.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14294.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14295.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14296.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14297.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14298.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(7068, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14299.rows), (11198, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14300.rows), (11352, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14301.rows), (11447, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14302.rows), (13566, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14303.rows), (17318, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14304.rows), (2602, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14305.rows), (8183, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14306.rows), (17356, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14307.rows), (8348, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14308.rows), (8402, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14309.rows), (8405, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14310.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14299.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14300.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14301.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14302.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14303.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14304.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14305.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14306.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14307.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14308.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14309.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14310.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(8529, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14311.rows), (8606, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14312.rows), (8610, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14313.rows), (2611, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14314.rows), (2746, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14315.rows), (2919, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14316.rows), (10798, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14317.rows), (10832, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14318.rows), (6462, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14319.rows), (11197, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14320.rows), (15873, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14321.rows), (11956, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14322.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14311.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14312.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14313.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14314.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14315.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14316.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14317.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14318.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14319.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14320.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14321.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14322.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(10785, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14323.rows), (8339, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14324.rows), (8697, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14325.rows), (10377, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14326.rows), (10454, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14327.rows), (15761, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14328.rows), (15918, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14329.rows), (6413, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14330.rows), (6498, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14331.rows), (14927, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14332.rows), (17171, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14333.rows), (15232, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14334.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14323.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14324.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14325.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14326.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14327.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14328.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14329.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14330.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14331.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14332.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14333.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14334.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(15249, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14335.rows), (15263, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14336.rows), (15289, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14337.rows), (15316, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14338.rows), (15340, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14339.rows), (18666, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14340.rows), (18664, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14341.rows), (18668, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14342.rows), (6535, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14343.rows), (6553, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14344.rows), (13514, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14345.rows), (13518, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14346.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14335.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14336.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14337.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14338.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14339.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14340.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14341.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14342.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14343.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14344.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14345.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14346.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(9420, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14347.rows), (8561, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14348.rows), (8569, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14349.rows), (13511, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14350.rows), (10014, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14351.rows), (2851, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14352.rows), (4157, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14353.rows), (8487, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14354.rows), (8656, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14355.rows), (8712, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14356.rows), (8797, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14357.rows), (13150, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14358.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14347.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14348.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14349.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14350.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14351.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14352.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14353.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14354.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14355.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14356.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14357.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14358.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(13358, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14359.rows), (4857, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14360.rows), (7045, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14361.rows), (7046, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14362.rows), (10494, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14363.rows), (18542, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14364.rows), (8439, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14365.rows), (8453, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14366.rows), (8466, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14367.rows), (8659, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14368.rows), (10447, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14369.rows), (14652, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14370.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14359.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14360.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14361.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14362.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14363.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14364.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14365.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14366.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14367.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14368.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14369.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14370.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(15808, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14371.rows), (17640, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14372.rows), (18004, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14373.rows), (6521, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14374.rows), (7314, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14375.rows), (7630, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14376.rows), (7799, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14377.rows), (8045, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14378.rows), (14045, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14379.rows), (17334, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14380.rows), (17357, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14381.rows), (8804, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14382.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14371.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14372.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14373.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14374.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14375.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14376.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14377.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14378.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14379.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14380.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14381.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14382.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(14004, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14383.rows), (3739, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14384.rows), (18555, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14385.rows), (17672, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14386.rows), (17688, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14387.rows), (3803, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14388.rows), (3830, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14389.rows), (4463, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14390.rows), (8802, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14391.rows), (7266, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14392.rows), (7476, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14393.rows), (7700, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14394.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14383.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14384.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14385.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14386.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14387.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14388.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14389.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14390.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14391.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14392.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14393.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14394.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(12892, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14395.rows), (4208, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14396.rows), (8789, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14397.rows), (7902, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14398.rows), (7993, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14399.rows), (7725, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14400.rows), (9781, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14401.rows), (6362, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14402.rows), (10628, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14403.rows), (12522, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14404.rows), (17223, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14405.rows), (11997, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14406.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14395.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14396.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14397.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14398.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14399.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14400.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14401.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14402.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14403.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14404.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14405.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14406.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(12203, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14407.rows), (9216, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14408.rows), (3612, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14409.rows), (8718, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14410.rows), (8801, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14411.rows), (6089, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14412.rows), (7977, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14413.rows), (9912, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14414.rows), (10023, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14415.rows), (12820, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14416.rows), (12821, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14417.rows), (12845, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14418.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14407.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14408.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14409.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14410.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14411.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14412.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14413.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14414.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14415.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14416.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14417.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14418.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(10635, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14419.rows), (15844, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14420.rows), (9932, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14421.rows), (7478, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14422.rows), (9270, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14423.rows), (9689, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14424.rows), (9398, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14425.rows), (9407, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14426.rows), (9431, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14427.rows), (9445, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14428.rows), (2727, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14429.rows), (9547, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14430.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14419.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14420.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14421.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14422.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14423.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14424.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14425.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14426.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14427.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14428.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14429.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14430.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(17250, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14431.rows), (9352, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14432.rows), (9233, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14433.rows), (13089, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14434.rows), (17290, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14435.rows), (17305, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14436.rows), (2623, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14437.rows), (2628, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14438.rows), (2796, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14439.rows), (3438, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14440.rows), (15917, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14441.rows), (18289, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14442.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14431.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14432.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14433.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14434.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14435.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14436.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14437.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14438.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14439.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14440.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14441.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14442.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(18625, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14443.rows), (9311, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14444.rows), (13211, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14445.rows), (9360, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14446.rows), (10395, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14447.rows), (10702, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14448.rows), (10913, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14449.rows), (11166, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14450.rows), (11324, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14451.rows), (11400, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14452.rows), (12790, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14453.rows), (12822, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14454.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14443.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14444.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14445.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14446.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14447.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14448.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14449.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14450.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14451.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14452.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14453.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14454.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(12846, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14455.rows), (12847, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14456.rows), (13124, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14457.rows), (14593, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14458.rows), (14614, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14459.rows), (14912, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14460.rows), (15892, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14461.rows), (15959, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14462.rows), (16542, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14463.rows), (16702, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14464.rows), (16769, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14465.rows), (17353, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14466.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14455.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14456.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14457.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14458.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14459.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14460.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14461.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14462.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14463.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14464.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14465.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14466.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(17373, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14467.rows), (17389, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14468.rows), (2959, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14469.rows), (9713, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14470.rows), (10444, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14471.rows), (10543, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14472.rows), (10694, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14473.rows), (10699, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14474.rows), (10787, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14475.rows), (10794, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14476.rows), (13410, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14477.rows), (14195, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14478.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14467.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14468.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14469.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14470.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14471.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14472.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14473.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14474.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14475.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14476.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14477.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14478.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(14215, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14479.rows), (14256, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14480.rows), (17664, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14481.rows), (18034, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14482.rows), (18616, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14483.rows), (4705, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14484.rows), (5391, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14485.rows), (5538, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14486.rows), (6382, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14487.rows), (6461, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14488.rows), (6542, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14489.rows), (8193, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14490.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14479.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14480.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14481.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14482.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14483.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14484.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14485.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14486.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14487.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14488.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14489.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14490.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(8229, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14491.rows), (11010, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14492.rows), (11047, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14493.rows), (11109, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14494.rows), (11150, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14495.rows), (11151, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14496.rows), (11206, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14497.rows), (11276, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14498.rows), (12291, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14499.rows), (12728, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14500.rows), (12758, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14501.rows), (12894, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14502.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14491.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14492.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14493.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14494.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14495.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14496.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14497.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14498.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14499.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14500.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14501.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14502.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(12948, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14503.rows), (12950, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14504.rows), (13024, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14505.rows), (13027, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14506.rows), (13624, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14507.rows), (13646, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14508.rows), (13664, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14509.rows), (13669, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14510.rows), (18494, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14511.rows), (18626, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14512.rows), (5037, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14513.rows), (6356, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14514.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14503.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14504.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14505.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14506.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14507.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14508.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14509.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14510.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14511.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14512.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14513.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14514.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(11875, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14515.rows), (12004, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14516.rows), (12994, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14517.rows), (13593, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14518.rows), (13629, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14519.rows), (13704, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14520.rows), (14098, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14521.rows), (17669, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14522.rows), (9449, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14523.rows), (10717, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14524.rows), (9657, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14525.rows), (8225, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14526.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14515.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14516.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14517.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14518.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14519.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14520.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14521.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14522.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14523.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14524.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14525.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14526.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(13837, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14527.rows), (15848, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14528.rows), (15860, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14529.rows), (12101, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14530.rows), (12108, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14531.rows), (12464, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14532.rows), (11960, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14533.rows), (12204, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14534.rows), (12263, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14535.rows), (17162, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14536.rows), (9882, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14537.rows), (10622, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14538.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14527.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14528.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14529.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14530.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14531.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14532.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14533.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14534.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14535.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14536.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14537.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14538.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(10626, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14539.rows), (10857, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14540.rows), (11045, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14541.rows), (11152, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14542.rows), (17668, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14543.rows), (9234, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14544.rows), (9255, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14545.rows), (17298, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14546.rows), (15668, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14547.rows), (16497, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14548.rows), (17081, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14549.rows), (14911, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14550.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14539.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14540.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14541.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14542.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14543.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14544.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14545.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14546.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14547.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14548.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14549.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14550.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(15413, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14551.rows), (13584, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14552.rows), (11851, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14553.rows), (12258, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14554.rows), (3670, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14555.rows), (18729, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14556.rows), (18740, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14557.rows), (18721, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14558.rows), (11858, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14559.rows), (18741, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14560.rows), (18016, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14561.rows), (9470, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14562.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14551.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14552.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14553.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14554.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14555.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14556.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14557.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14558.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14559.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14560.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14561.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14562.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(9797, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14563.rows), (9899, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14564.rows), (9463, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14565.rows), (9814, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14566.rows), (9918, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14567.rows), (9922, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14568.rows), (10035, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14569.rows), (14817, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14570.rows), (14867, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14571.rows), (7224, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14572.rows), (7390, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14573.rows), (9821, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14574.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14563.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14564.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14565.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14566.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14567.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14568.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14569.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14570.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14571.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14572.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14573.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14574.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(10518, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14575.rows), (5049, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14576.rows), (7642, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14577.rows), (9335, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14578.rows), (6342, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14579.rows), (6400, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14580.rows), (11941, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14581.rows), (11959, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14582.rows), (7228, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14583.rows), (7446, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14584.rows), (7723, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14585.rows), (7634, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14586.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14575.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14576.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14577.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14578.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14579.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14580.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14581.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14582.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14583.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14584.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14585.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14586.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(13464, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14587.rows), (12886, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14588.rows), (10831, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14589.rows), (6475, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14590.rows), (6455, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14591.rows), (9890, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14592.rows), (8340, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14593.rows), (13176, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14594.rows), (7484, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14595.rows), (7708, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14596.rows), (7881, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14597.rows), (13221, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14598.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14587.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14588.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14589.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14590.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14591.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14592.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14593.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14594.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14595.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14596.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14597.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14598.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(16742, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14599.rows), (15610, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14600.rows), (6414, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14601.rows), (6432, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14602.rows), (6512, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14603.rows), (7905, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14604.rows), (6441, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14605.rows), (12945, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14606.rows), (9753, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14607.rows), (9901, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14608.rows), (9260, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14609.rows), (14919, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14610.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14599.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14600.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14601.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14602.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14603.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14604.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14605.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14606.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14607.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14608.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14609.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14610.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(9060, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14611.rows), (3850, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14612.rows), (15910, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14613.rows), (9064, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14614.rows), (7240, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14615.rows), (7247, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14616.rows), (7251, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14617.rows), (10486, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14618.rows), (11167, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14619.rows), (11401, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14620.rows), (15879, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14621.rows), (17149, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14622.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14611.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14612.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14613.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14614.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14615.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14616.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14617.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14618.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14619.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14620.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14621.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14622.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(10839, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14623.rows), (17520, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14624.rows), (6995, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14625.rows), (13555, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14626.rows), (7483, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14627.rows), (7490, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14628.rows), (7341, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14629.rows), (7422, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14630.rows), (9151, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14631.rows), (9516, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14632.rows), (9606, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14633.rows), (9433, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14634.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14623.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14624.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14625.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14626.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14627.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14628.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14629.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14630.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14631.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14632.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14633.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14634.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(2656, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14635.rows), (13400, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14636.rows), (9152, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14637.rows), (2790, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14638.rows), (17525, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14639.rows), (17535, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14640.rows), (11097, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14641.rows), (11264, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14642.rows), (13236, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14643.rows), (10541, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14644.rows), (7028, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14645.rows), (13025, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14646.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14635.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14636.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14637.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14638.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14639.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14640.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14641.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14642.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14643.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14644.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14645.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14646.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(9254, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14647.rows), (9405, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14648.rows), (9144, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14649.rows), (10411, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14650.rows), (10754, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14651.rows), (10512, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14652.rows), (17155, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14653.rows), (17490, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14654.rows), (6773, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14655.rows), (6793, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14656.rows), (7904, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14657.rows), (8054, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14658.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14647.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14648.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14649.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14650.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14651.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14652.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14653.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14654.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14655.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14656.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14657.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14658.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(8071, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14659.rows), (8079, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14660.rows), (2609, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14661.rows), (13327, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14662.rows), (9465, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14663.rows), (7276, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14664.rows), (17291, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14665.rows), (10679, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14666.rows), (10760, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14667.rows), (10520, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14668.rows), (12577, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14669.rows), (12252, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14670.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14659.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14660.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14661.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14662.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14663.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14664.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14665.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14666.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14667.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14668.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14669.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14670.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(12315, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14671.rows), (12785, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14672.rows), (17505, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14673.rows), (7617, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14674.rows), (8068, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14675.rows), (8069, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14676.rows), (12693, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14677.rows), (9214, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14678.rows), (17179, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14679.rows), (4648, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14680.rows), (4706, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14681.rows), (10855, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14682.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14671.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14672.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14673.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14674.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14675.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14676.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14677.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14678.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14679.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14680.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14681.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14682.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(2607, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14683.rows), (17340, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14684.rows), (5406, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14685.rows), (8228, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14686.rows), (9892, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14687.rows), (2640, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14688.rows), (2843, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14689.rows), (9645, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14690.rows), (9650, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14691.rows), (9654, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14692.rows), (13269, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14693.rows), (10003, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14694.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14683.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14684.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14685.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14686.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14687.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14688.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14689.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14690.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14691.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14692.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14693.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14694.first_cover

end Group038

namespace Group039

def models : List (Nat × Rows) := [(11178, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14695.rows), (10641, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14696.rows), (12844, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14697.rows), (13173, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14698.rows), (15991, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14699.rows), (10384, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14700.rows), (16733, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14701.rows), (17554, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14702.rows), (5542, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14703.rows), (13776, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14704.rows), (17717, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14705.rows), (6467, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14706.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14695.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14696.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14697.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14698.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14699.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14700.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14701.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14702.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14703.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14704.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14705.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14706.first_cover

end Group039

namespace Group040

def models : List (Nat × Rows) := [(2827, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14707.rows), (4854, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14708.rows), (9905, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14709.rows), (4160, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14710.rows), (8653, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14711.rows), (4712, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14712.rows), (4714, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14713.rows), (5894, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14714.rows), (7059, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14715.rows), (7086, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14716.rows), (7302, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14717.rows), (7433, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14718.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14707.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14708.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14709.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14710.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14711.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14712.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14713.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14714.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14715.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14716.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14717.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14718.first_cover

end Group040

namespace Group041

def models : List (Nat × Rows) := [(10840, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14719.rows), (6929, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14720.rows), (6933, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14721.rows), (6949, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14722.rows), (8756, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14723.rows), (11195, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14724.rows), (9349, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14725.rows), (9358, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14726.rows), (8521, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14727.rows), (13087, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14728.rows), (13164, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14729.rows), (17306, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14730.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14719.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14720.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14721.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14722.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14723.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14724.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14725.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14726.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14727.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14728.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14729.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14730.first_cover

end Group041

namespace Group042

def models : List (Nat × Rows) := [(13183, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14731.rows), (13297, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14732.rows), (13300, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14733.rows), (13313, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14734.rows), (8179, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14735.rows), (8185, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14736.rows), (10231, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14737.rows), (10245, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14738.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14731.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14732.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14733.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14734.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14735.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14736.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14737.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart14738.first_cover

end Group042

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models)))) ++ (((Group010.models ++ Group011.models) ++ (Group012.models ++ (Group013.models ++ Group014.models))) ++ ((Group015.models ++ (Group016.models ++ Group017.models)) ++ (Group018.models ++ (Group019.models ++ Group020.models))))) ++ ((((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models))) ++ ((Group026.models ++ (Group027.models ++ Group028.models)) ++ (Group029.models ++ (Group030.models ++ Group031.models)))) ++ (((Group032.models ++ Group033.models) ++ (Group034.models ++ (Group035.models ++ Group036.models))) ++ ((Group037.models ++ (Group038.models ++ Group039.models)) ++ (Group040.models ++ (Group041.models ++ Group042.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions (DispositionBank.append Group013.dispositions Group014.dispositions))) (DispositionBank.append (DispositionBank.append Group015.dispositions (DispositionBank.append Group016.dispositions Group017.dispositions)) (DispositionBank.append Group018.dispositions (DispositionBank.append Group019.dispositions Group020.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions))) (DispositionBank.append (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)) (DispositionBank.append Group029.dispositions (DispositionBank.append Group030.dispositions Group031.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group032.dispositions Group033.dispositions) (DispositionBank.append Group034.dispositions (DispositionBank.append Group035.dispositions Group036.dispositions))) (DispositionBank.append (DispositionBank.append Group037.dispositions (DispositionBank.append Group038.dispositions Group039.dispositions)) (DispositionBank.append Group040.dispositions (DispositionBank.append Group041.dispositions Group042.dispositions))))))

theorem count : models.length = 512 := rfl

#print axioms complete
#print axioms count
end RankedCover14227To14739

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
