module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02833To02845
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02845To02857
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02857To02869
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02869To02881
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02881To02893
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02893To02905
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02905To02917
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02917To02929
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02929To02941
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02941To02953
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02953To02965
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02965To02977
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02977To02989
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt02989To03001
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03001To03013
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03013To03025
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03025To03037
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03037To03049
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03049To03061
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03061To03073
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03073To03085
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03085To03097
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03097To03109
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03109To03121
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03121To03133
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03133To03145
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03145To03157
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03157To03169
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03169To03181
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03181To03193
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03193To03205
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03205To03217
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03217To03229
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03229To03241
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03241To03253
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03253To03265
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03265To03277
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03277To03289
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03289To03301
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03301To03313
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03313To03325
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03325To03337
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03337To03345

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover02833To03345

namespace Group000

def models : List (Nat × Rows) := [(300, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02833.rows), (311, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02834.rows), (312, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02835.rows), (314, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02836.rows), (336, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02837.rows), (417, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02838.rows), (449, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02839.rows), (456, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02840.rows), (463, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02841.rows), (464, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02842.rows), (469, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02843.rows), (473, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02844.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02833.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02834.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02835.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02836.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02837.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02838.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02839.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02840.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02841.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02842.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02843.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02844.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(503, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02845.rows), (533, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02846.rows), (534, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02847.rows), (538, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02848.rows), (541, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02849.rows), (542, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02850.rows), (543, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02851.rows), (557, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02852.rows), (567, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02853.rows), (582, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02854.rows), (598, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02855.rows), (601, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02856.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02845.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02846.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02847.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02848.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02849.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02850.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02851.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02852.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02853.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02854.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02855.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02856.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(606, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02857.rows), (613, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02858.rows), (622, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02859.rows), (664, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02860.rows), (685, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02861.rows), (690, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02862.rows), (694, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02863.rows), (714, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02864.rows), (715, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02865.rows), (739, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02866.rows), (743, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02867.rows), (761, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02868.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02857.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02858.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02859.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02860.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02861.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02862.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02863.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02864.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02865.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02866.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02867.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02868.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(782, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02869.rows), (824, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02870.rows), (834, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02871.rows), (858, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02872.rows), (876, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02873.rows), (879, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02874.rows), (890, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02875.rows), (923, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02876.rows), (925, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02877.rows), (996, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02878.rows), (1021, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02879.rows), (1024, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02880.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02869.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02870.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02871.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02872.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02873.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02874.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02875.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02876.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02877.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02878.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02879.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02880.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(1033, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02881.rows), (1051, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02882.rows), (1052, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02883.rows), (1055, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02884.rows), (1068, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02885.rows), (1088, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02886.rows), (1091, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02887.rows), (1102, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02888.rows), (1110, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02889.rows), (1193, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02890.rows), (1208, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02891.rows), (1223, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02892.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02881.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02882.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02883.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02884.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02885.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02886.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02887.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02888.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02889.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02890.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02891.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02892.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(1307, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02893.rows), (1332, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02894.rows), (1335, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02895.rows), (1368, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02896.rows), (1392, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02897.rows), (1417, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02898.rows), (1441, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02899.rows), (1523, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02900.rows), (1553, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02901.rows), (1599, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02902.rows), (1601, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02903.rows), (1649, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02904.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02893.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02894.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02895.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02896.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02897.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02898.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02899.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02900.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02901.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02902.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02903.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02904.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(1691, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02905.rows), (1775, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02906.rows), (1850, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02907.rows), (1888, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02908.rows), (1889, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02909.rows), (1891, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02910.rows), (1904, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02911.rows), (1934, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02912.rows), (1937, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02913.rows), (1941, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02914.rows), (1942, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02915.rows), (1948, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02916.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02905.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02906.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02907.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02908.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02909.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02910.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02911.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02912.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02913.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02914.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02915.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02916.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(2028, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02917.rows), (2033, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02918.rows), (2042, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02919.rows), (2058, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02920.rows), (2086, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02921.rows), (2096, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02922.rows), (2131, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02923.rows), (2140, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02924.rows), (2256, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02925.rows), (2337, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02926.rows), (2377, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02927.rows), (2480, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02928.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02917.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02918.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02919.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02920.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02921.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02922.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02923.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02924.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02925.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02926.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02927.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02928.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(3152, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02929.rows), (3159, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02930.rows), (4586, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02931.rows), (5157, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02932.rows), (5871, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02933.rows), (5962, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02934.rows), (6026, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02935.rows), (9343, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02936.rows), (9354, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02937.rows), (9866, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02938.rows), (2629, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02939.rows), (8729, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02940.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02929.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02930.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02931.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02932.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02933.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02934.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02935.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02936.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02937.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02938.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02939.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02940.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(9517, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02941.rows), (16059, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02942.rows), (16123, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02943.rows), (6454, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02944.rows), (18189, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02945.rows), (2524, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02946.rows), (2531, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02947.rows), (2555, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02948.rows), (2559, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02949.rows), (2564, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02950.rows), (2589, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02951.rows), (2615, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02952.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02941.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02942.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02943.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02944.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02945.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02946.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02947.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02948.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02949.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02950.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02951.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02952.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(6326, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02953.rows), (6327, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02954.rows), (6328, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02955.rows), (6336, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02956.rows), (6380, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02957.rows), (6410, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02958.rows), (6438, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02959.rows), (6541, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02960.rows), (6543, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02961.rows), (6814, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02962.rows), (6815, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02963.rows), (7003, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02964.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02953.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02954.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02955.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02956.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02957.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02958.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02959.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02960.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02961.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02962.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02963.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02964.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(7290, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02965.rows), (8005, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02966.rows), (8006, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02967.rows), (8008, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02968.rows), (8009, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02969.rows), (8016, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02970.rows), (8019, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02971.rows), (8025, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02972.rows), (8062, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02973.rows), (8065, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02974.rows), (8149, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02975.rows), (8158, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02976.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02965.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02966.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02967.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02968.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02969.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02970.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02971.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02972.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02973.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02974.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02975.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02976.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(8168, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02977.rows), (8213, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02978.rows), (8220, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02979.rows), (8257, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02980.rows), (8333, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02981.rows), (8335, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02982.rows), (8385, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02983.rows), (8395, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02984.rows), (8447, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02985.rows), (8512, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02986.rows), (8518, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02987.rows), (8520, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02988.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02977.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02978.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02979.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02980.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02981.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02982.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02983.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02984.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02985.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02986.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02987.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02988.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(9091, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02989.rows), (9116, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02990.rows), (9120, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02991.rows), (9122, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02992.rows), (9143, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02993.rows), (9149, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02994.rows), (9218, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02995.rows), (9291, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02996.rows), (9296, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02997.rows), (9303, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02998.rows), (9328, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02999.rows), (9379, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03000.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02989.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02990.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02991.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02992.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02993.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02994.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02995.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02996.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02997.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02998.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart02999.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03000.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(9391, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03001.rows), (9395, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03002.rows), (9396, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03003.rows), (9416, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03004.rows), (9423, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03005.rows), (9424, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03006.rows), (9504, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03007.rows), (9509, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03008.rows), (9511, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03009.rows), (9514, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03010.rows), (9515, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03011.rows), (9529, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03012.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03001.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03002.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03003.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03004.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03005.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03006.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03007.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03008.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03009.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03010.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03011.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03012.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(9531, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03013.rows), (9600, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03014.rows), (9609, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03015.rows), (9613, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03016.rows), (9616, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03017.rows), (9618, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03018.rows), (9619, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03019.rows), (9626, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03020.rows), (9688, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03021.rows), (9696, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03022.rows), (9745, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03023.rows), (9749, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03024.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03013.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03014.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03015.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03016.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03017.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03018.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03019.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03020.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03021.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03022.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03023.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03024.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(9750, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03025.rows), (9751, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03026.rows), (9766, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03027.rows), (9767, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03028.rows), (9769, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03029.rows), (9852, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03030.rows), (9869, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03031.rows), (9873, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03032.rows), (9972, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03033.rows), (9989, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03034.rows), (10352, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03035.rows), (10361, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03036.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03025.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03026.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03027.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03028.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03029.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03030.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03031.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03032.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03033.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03034.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03035.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03036.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(10363, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03037.rows), (10385, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03038.rows), (10397, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03039.rows), (10404, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03040.rows), (10451, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03041.rows), (10601, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03042.rows), (10602, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03043.rows), (10607, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03044.rows), (10608, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03045.rows), (10612, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03046.rows), (10668, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03047.rows), (10686, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03048.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03037.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03038.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03039.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03040.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03041.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03042.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03043.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03044.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03045.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03046.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03047.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03048.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(10690, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03049.rows), (10738, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03050.rows), (10741, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03051.rows), (10744, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03052.rows), (10752, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03053.rows), (10789, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03054.rows), (10877, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03055.rows), (10965, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03056.rows), (10970, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03057.rows), (10971, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03058.rows), (10973, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03059.rows), (10976, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03060.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03049.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03050.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03051.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03052.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03053.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03054.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03055.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03056.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03057.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03058.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03059.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03060.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(10978, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03061.rows), (11020, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03062.rows), (11027, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03063.rows), (11051, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03064.rows), (11088, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03065.rows), (11098, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03066.rows), (11102, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03067.rows), (11104, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03068.rows), (11106, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03069.rows), (11147, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03070.rows), (11158, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03071.rows), (11165, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03072.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03061.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03062.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03063.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03064.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03065.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03066.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03067.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03068.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03069.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03070.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03071.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03072.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(11174, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03073.rows), (11216, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03074.rows), (11260, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03075.rows), (11269, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03076.rows), (11271, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03077.rows), (11273, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03078.rows), (11307, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03079.rows), (11368, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03080.rows), (11387, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03081.rows), (11415, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03082.rows), (11440, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03083.rows), (11856, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03084.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03073.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03074.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03075.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03076.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03077.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03078.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03079.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03080.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03081.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03082.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03083.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03084.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(12677, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03085.rows), (12700, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03086.rows), (12701, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03087.rows), (12815, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03088.rows), (12839, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03089.rows), (12989, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03090.rows), (13022, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03091.rows), (13090, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03092.rows), (13107, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03093.rows), (13151, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03094.rows), (13170, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03095.rows), (13372, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03096.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03085.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03086.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03087.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03088.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03089.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03090.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03091.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03092.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03093.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03094.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03095.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03096.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(13393, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03097.rows), (13417, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03098.rows), (13422, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03099.rows), (13431, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03100.rows), (13467, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03101.rows), (13470, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03102.rows), (13482, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03103.rows), (13618, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03104.rows), (13626, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03105.rows), (13644, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03106.rows), (13649, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03107.rows), (13683, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03108.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03097.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03098.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03099.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03100.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03101.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03102.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03103.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03104.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03105.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03106.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03107.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03108.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(13701, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03109.rows), (13714, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03110.rows), (13735, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03111.rows), (13747, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03112.rows), (13780, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03113.rows), (13807, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03114.rows), (13808, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03115.rows), (13811, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03116.rows), (13867, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03117.rows), (13918, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03118.rows), (13921, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03119.rows), (13974, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03120.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03109.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03110.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03111.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03112.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03113.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03114.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03115.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03116.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03117.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03118.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03119.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03120.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(13976, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03121.rows), (14006, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03122.rows), (14011, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03123.rows), (14015, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03124.rows), (14145, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03125.rows), (14160, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03126.rows), (14161, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03127.rows), (14172, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03128.rows), (14205, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03129.rows), (14230, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03130.rows), (14259, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03131.rows), (14267, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03132.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03121.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03122.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03123.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03124.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03125.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03126.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03127.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03128.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03129.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03130.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03131.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03132.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(14272, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03133.rows), (14273, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03134.rows), (14301, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03135.rows), (14315, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03136.rows), (14335, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03137.rows), (14338, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03138.rows), (14339, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03139.rows), (14342, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03140.rows), (14364, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03141.rows), (14366, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03142.rows), (14368, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03143.rows), (14377, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03144.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03133.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03134.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03135.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03136.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03137.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03138.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03139.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03140.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03141.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03142.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03143.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03144.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(14382, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03145.rows), (14383, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03146.rows), (14395, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03147.rows), (14399, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03148.rows), (14436, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03149.rows), (14438, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03150.rows), (14439, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03151.rows), (14440, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03152.rows), (14445, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03153.rows), (14672, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03154.rows), (14740, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03155.rows), (14779, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03156.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03145.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03146.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03147.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03148.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03149.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03150.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03151.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03152.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03153.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03154.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03155.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03156.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(14818, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03157.rows), (14821, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03158.rows), (14875, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03159.rows), (14894, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03160.rows), (15071, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03161.rows), (15631, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03162.rows), (15911, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03163.rows), (15920, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03164.rows), (17164, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03165.rows), (17332, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03166.rows), (17372, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03167.rows), (17473, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03168.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03157.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03158.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03159.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03160.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03161.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03162.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03163.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03164.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03165.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03166.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03167.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03168.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(17551, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03169.rows), (17560, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03170.rows), (17562, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03171.rows), (17583, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03172.rows), (17663, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03173.rows), (17829, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03174.rows), (17922, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03175.rows), (18141, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03176.rows), (18146, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03177.rows), (18219, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03178.rows), (18238, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03179.rows), (18624, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03180.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03169.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03170.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03171.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03172.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03173.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03174.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03175.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03176.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03177.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03178.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03179.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03180.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(18631, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03181.rows), (18662, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03182.rows), (72, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03183.rows), (87, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03184.rows), (97, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03185.rows), (99, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03186.rows), (112, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03187.rows), (235, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03188.rows), (1797, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03189.rows), (1849, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03190.rows), (1864, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03191.rows), (1892, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03192.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03181.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03182.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03183.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03184.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03185.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03186.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03187.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03188.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03189.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03190.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03191.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03192.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(1913, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03193.rows), (1947, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03194.rows), (1956, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03195.rows), (1969, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03196.rows), (1988, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03197.rows), (1998, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03198.rows), (2002, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03199.rows), (2004, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03200.rows), (2016, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03201.rows), (2044, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03202.rows), (2051, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03203.rows), (2075, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03204.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03193.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03194.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03195.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03196.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03197.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03198.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03199.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03200.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03201.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03202.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03203.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03204.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(2147, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03205.rows), (2240, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03206.rows), (2255, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03207.rows), (2271, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03208.rows), (2422, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03209.rows), (2454, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03210.rows), (2477, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03211.rows), (4302, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03212.rows), (4601, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03213.rows), (5030, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03214.rows), (5293, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03215.rows), (5301, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03216.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03205.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03206.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03207.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03208.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03209.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03210.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03211.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03212.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03213.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03214.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03215.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03216.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(6049, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03217.rows), (8390, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03218.rows), (2570, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03219.rows), (2626, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03220.rows), (6701, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03221.rows), (8012, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03222.rows), (8029, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03223.rows), (8031, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03224.rows), (8261, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03225.rows), (8329, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03226.rows), (9126, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03227.rows), (9621, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03228.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03217.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03218.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03219.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03220.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03221.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03222.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03223.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03224.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03225.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03226.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03227.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03228.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(10675, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03229.rows), (10698, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03230.rows), (11001, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03231.rows), (11133, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03232.rows), (11163, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03233.rows), (11211, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03234.rows), (13781, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03235.rows), (13926, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03236.rows), (14250, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03237.rows), (14275, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03238.rows), (14276, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03239.rows), (14615, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03240.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03229.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03230.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03231.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03232.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03233.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03234.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03235.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03236.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03237.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03238.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03239.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03240.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(9856, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03241.rows), (9139, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03242.rows), (9754, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03243.rows), (8517, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03244.rows), (8587, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03245.rows), (10446, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03246.rows), (14841, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03247.rows), (8726, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03248.rows), (18149, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03249.rows), (7, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03250.rows), (8, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03251.rows), (11, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03252.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03241.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03242.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03243.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03244.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03245.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03246.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03247.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03248.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03249.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03250.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03251.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03252.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(13, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03253.rows), (14, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03254.rows), (18, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03255.rows), (23, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03256.rows), (25, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03257.rows), (30, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03258.rows), (64, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03259.rows), (66, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03260.rows), (68, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03261.rows), (69, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03262.rows), (70, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03263.rows), (74, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03264.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03253.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03254.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03255.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03256.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03257.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03258.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03259.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03260.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03261.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03262.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03263.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03264.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(75, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03265.rows), (82, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03266.rows), (86, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03267.rows), (88, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03268.rows), (104, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03269.rows), (111, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03270.rows), (201, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03271.rows), (202, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03272.rows), (204, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03273.rows), (210, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03274.rows), (217, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03275.rows), (222, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03276.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03265.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03266.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03267.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03268.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03269.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03270.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03271.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03272.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03273.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03274.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03275.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03276.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(231, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03277.rows), (237, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03278.rows), (256, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03279.rows), (379, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03280.rows), (1743, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03281.rows), (1744, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03282.rows), (1777, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03283.rows), (1780, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03284.rows), (1781, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03285.rows), (1792, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03286.rows), (1793, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03287.rows), (1795, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03288.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03277.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03278.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03279.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03280.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03281.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03282.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03283.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03284.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03285.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03286.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03287.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03288.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(1800, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03289.rows), (1802, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03290.rows), (1803, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03291.rows), (1805, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03292.rows), (1823, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03293.rows), (1828, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03294.rows), (1830, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03295.rows), (1831, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03296.rows), (1833, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03297.rows), (1837, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03298.rows), (1840, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03299.rows), (1841, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03300.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03289.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03290.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03291.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03292.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03293.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03294.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03295.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03296.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03297.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03298.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03299.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03300.first_cover

end Group038

namespace Group039

def models : List (Nat × Rows) := [(1847, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03301.rows), (1851, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03302.rows), (1866, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03303.rows), (1868, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03304.rows), (1879, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03305.rows), (1880, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03306.rows), (1885, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03307.rows), (1890, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03308.rows), (1894, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03309.rows), (1895, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03310.rows), (1896, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03311.rows), (1903, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03312.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03301.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03302.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03303.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03304.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03305.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03306.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03307.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03308.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03309.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03310.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03311.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03312.first_cover

end Group039

namespace Group040

def models : List (Nat × Rows) := [(1908, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03313.rows), (1910, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03314.rows), (1914, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03315.rows), (1916, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03316.rows), (1921, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03317.rows), (1925, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03318.rows), (1926, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03319.rows), (1927, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03320.rows), (1933, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03321.rows), (1944, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03322.rows), (1950, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03323.rows), (1952, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03324.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03313.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03314.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03315.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03316.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03317.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03318.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03319.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03320.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03321.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03322.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03323.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03324.first_cover

end Group040

namespace Group041

def models : List (Nat × Rows) := [(1953, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03325.rows), (1960, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03326.rows), (1978, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03327.rows), (1983, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03328.rows), (1985, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03329.rows), (1995, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03330.rows), (2000, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03331.rows), (2003, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03332.rows), (2011, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03333.rows), (2024, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03334.rows), (2030, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03335.rows), (2031, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03336.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03325.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03326.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03327.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03328.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03329.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03330.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03331.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03332.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03333.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03334.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03335.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03336.first_cover

end Group041

namespace Group042

def models : List (Nat × Rows) := [(2037, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03337.rows), (2041, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03338.rows), (2045, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03339.rows), (2046, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03340.rows), (2063, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03341.rows), (2070, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03342.rows), (2113, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03343.rows), (2119, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03344.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03337.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03338.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03339.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03340.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03341.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03342.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03343.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03344.first_cover

end Group042

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models)))) ++ (((Group010.models ++ Group011.models) ++ (Group012.models ++ (Group013.models ++ Group014.models))) ++ ((Group015.models ++ (Group016.models ++ Group017.models)) ++ (Group018.models ++ (Group019.models ++ Group020.models))))) ++ ((((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models))) ++ ((Group026.models ++ (Group027.models ++ Group028.models)) ++ (Group029.models ++ (Group030.models ++ Group031.models)))) ++ (((Group032.models ++ Group033.models) ++ (Group034.models ++ (Group035.models ++ Group036.models))) ++ ((Group037.models ++ (Group038.models ++ Group039.models)) ++ (Group040.models ++ (Group041.models ++ Group042.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions (DispositionBank.append Group013.dispositions Group014.dispositions))) (DispositionBank.append (DispositionBank.append Group015.dispositions (DispositionBank.append Group016.dispositions Group017.dispositions)) (DispositionBank.append Group018.dispositions (DispositionBank.append Group019.dispositions Group020.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions))) (DispositionBank.append (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)) (DispositionBank.append Group029.dispositions (DispositionBank.append Group030.dispositions Group031.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group032.dispositions Group033.dispositions) (DispositionBank.append Group034.dispositions (DispositionBank.append Group035.dispositions Group036.dispositions))) (DispositionBank.append (DispositionBank.append Group037.dispositions (DispositionBank.append Group038.dispositions Group039.dispositions)) (DispositionBank.append Group040.dispositions (DispositionBank.append Group041.dispositions Group042.dispositions))))))

theorem count : models.length = 512 := rfl

#print axioms complete
#print axioms count
end RankedCover02833To03345

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
