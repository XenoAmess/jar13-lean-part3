module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04881To04893
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04893To04905
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04905To04917
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04917To04929
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04929To04941
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04941To04953
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04953To04965
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04965To04977
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04977To04989
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04989To05001
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05001To05013
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05013To05025
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05025To05037
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05037To05049
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05049To05061
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05061To05073
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05073To05085
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05085To05097
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05097To05109
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05109To05121
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05121To05133
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05133To05145
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05145To05157
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05157To05169
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05169To05181
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05181To05193
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05193To05205
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05205To05217
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05217To05229
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05229To05241
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05241To05253
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05253To05265
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05265To05277
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05277To05289
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05289To05301
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05301To05313
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05313To05325
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05325To05337
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05337To05341

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover04881To05341

namespace Group000

def models : List (Nat × Rows) := [(3344, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04881.rows), (3346, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04882.rows), (3347, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04883.rows), (3349, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04884.rows), (3353, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04885.rows), (3356, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04886.rows), (3357, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04887.rows), (3364, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04888.rows), (3368, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04889.rows), (3369, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04890.rows), (3370, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04891.rows), (3409, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04892.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04881.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04882.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04883.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04884.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04885.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04886.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04887.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04888.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04889.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04890.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04891.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04892.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(3411, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04893.rows), (3464, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04894.rows), (3465, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04895.rows), (3486, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04896.rows), (3498, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04897.rows), (3503, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04898.rows), (3514, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04899.rows), (3526, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04900.rows), (3533, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04901.rows), (3534, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04902.rows), (3542, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04903.rows), (3545, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04904.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04893.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04894.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04895.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04896.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04897.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04898.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04899.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04900.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04901.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04902.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04903.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04904.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(3546, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04905.rows), (3547, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04906.rows), (3549, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04907.rows), (3551, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04908.rows), (3552, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04909.rows), (3553, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04910.rows), (3562, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04911.rows), (3567, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04912.rows), (3569, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04913.rows), (3576, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04914.rows), (3580, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04915.rows), (3586, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04916.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04905.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04906.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04907.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04908.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04909.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04910.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04911.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04912.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04913.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04914.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04915.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04916.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(3587, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04917.rows), (3719, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04918.rows), (3737, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04919.rows), (3742, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04920.rows), (3746, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04921.rows), (3747, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04922.rows), (3748, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04923.rows), (3754, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04924.rows), (3756, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04925.rows), (3765, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04926.rows), (3767, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04927.rows), (3773, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04928.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04917.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04918.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04919.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04920.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04921.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04922.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04923.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04924.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04925.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04926.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04927.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04928.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(3775, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04929.rows), (3776, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04930.rows), (3783, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04931.rows), (3809, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04932.rows), (3810, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04933.rows), (3813, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04934.rows), (3814, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04935.rows), (3821, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04936.rows), (3937, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04937.rows), (3942, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04938.rows), (3944, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04939.rows), (3954, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04940.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04929.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04930.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04931.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04932.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04933.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04934.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04935.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04936.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04937.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04938.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04939.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04940.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(3971, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04941.rows), (4014, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04942.rows), (4018, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04943.rows), (4020, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04944.rows), (4021, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04945.rows), (4034, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04946.rows), (4036, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04947.rows), (4038, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04948.rows), (4039, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04949.rows), (4053, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04950.rows), (4060, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04951.rows), (4128, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04952.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04941.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04942.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04943.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04944.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04945.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04946.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04947.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04948.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04949.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04950.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04951.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04952.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(4210, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04953.rows), (4214, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04954.rows), (4216, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04955.rows), (4217, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04956.rows), (4222, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04957.rows), (4230, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04958.rows), (4234, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04959.rows), (4235, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04960.rows), (4265, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04961.rows), (4266, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04962.rows), (4268, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04963.rows), (4299, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04964.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04953.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04954.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04955.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04956.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04957.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04958.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04959.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04960.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04961.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04962.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04963.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04964.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(4334, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04965.rows), (4372, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04966.rows), (4403, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04967.rows), (4469, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04968.rows), (4471, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04969.rows), (4472, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04970.rows), (4473, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04971.rows), (4474, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04972.rows), (4481, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04973.rows), (4507, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04974.rows), (4521, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04975.rows), (4649, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04976.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04965.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04966.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04967.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04968.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04969.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04970.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04971.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04972.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04973.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04974.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04975.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04976.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(4720, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04977.rows), (4835, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04978.rows), (4841, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04979.rows), (4852, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04980.rows), (4933, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04981.rows), (4937, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04982.rows), (4944, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04983.rows), (4986, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04984.rows), (5040, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04985.rows), (5043, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04986.rows), (5081, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04987.rows), (5090, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04988.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04977.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04978.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04979.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04980.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04981.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04982.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04983.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04984.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04985.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04986.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04987.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04988.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(5118, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04989.rows), (5134, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04990.rows), (5143, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04991.rows), (5160, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04992.rows), (5165, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04993.rows), (5284, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04994.rows), (5297, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04995.rows), (5486, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04996.rows), (5535, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04997.rows), (5632, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04998.rows), (5639, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04999.rows), (5652, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05000.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04989.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04990.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04991.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04992.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04993.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04994.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04995.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04996.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04997.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04998.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04999.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05000.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(5683, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05001.rows), (5684, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05002.rows), (5735, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05003.rows), (5753, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05004.rows), (5785, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05005.rows), (5838, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05006.rows), (5841, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05007.rows), (5842, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05008.rows), (5850, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05009.rows), (5853, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05010.rows), (5868, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05011.rows), (5882, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05012.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05001.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05002.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05003.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05004.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05005.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05006.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05007.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05008.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05009.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05010.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05011.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05012.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(5959, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05013.rows), (5986, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05014.rows), (6003, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05015.rows), (6100, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05016.rows), (6103, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05017.rows), (6109, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05018.rows), (6111, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05019.rows), (6112, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05020.rows), (6120, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05021.rows), (6121, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05022.rows), (6123, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05023.rows), (6128, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05024.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05013.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05014.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05015.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05016.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05017.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05018.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05019.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05020.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05021.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05022.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05023.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05024.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(6129, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05025.rows), (6131, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05026.rows), (6134, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05027.rows), (6140, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05028.rows), (6142, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05029.rows), (6147, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05030.rows), (6148, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05031.rows), (6151, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05032.rows), (6160, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05033.rows), (6172, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05034.rows), (6175, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05035.rows), (6239, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05036.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05025.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05026.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05027.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05028.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05029.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05030.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05031.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05032.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05033.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05034.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05035.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05036.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(6291, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05037.rows), (6365, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05038.rows), (6373, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05039.rows), (6416, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05040.rows), (6497, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05041.rows), (6627, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05042.rows), (6628, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05043.rows), (6629, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05044.rows), (6639, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05045.rows), (6655, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05046.rows), (6665, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05047.rows), (6726, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05048.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05037.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05038.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05039.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05040.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05041.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05042.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05043.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05044.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05045.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05046.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05047.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05048.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(6727, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05049.rows), (6734, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05050.rows), (6770, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05051.rows), (6790, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05052.rows), (6866, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05053.rows), (6946, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05054.rows), (7030, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05055.rows), (7477, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05056.rows), (7533, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05057.rows), (7558, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05058.rows), (7659, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05059.rows), (7665, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05060.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05049.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05050.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05051.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05052.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05053.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05054.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05055.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05056.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05057.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05058.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05059.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05060.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(7675, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05061.rows), (7682, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05062.rows), (7695, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05063.rows), (7860, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05064.rows), (7954, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05065.rows), (7958, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05066.rows), (7964, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05067.rows), (8127, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05068.rows), (8205, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05069.rows), (8206, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05070.rows), (8293, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05071.rows), (8294, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05072.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05061.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05062.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05063.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05064.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05065.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05066.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05067.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05068.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05069.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05070.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05071.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05072.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(8322, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05073.rows), (8381, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05074.rows), (8443, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05075.rows), (8579, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05076.rows), (8854, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05077.rows), (8891, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05078.rows), (8892, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05079.rows), (8893, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05080.rows), (8910, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05081.rows), (8915, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05082.rows), (8924, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05083.rows), (8934, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05084.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05073.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05074.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05075.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05076.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05077.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05078.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05079.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05080.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05081.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05082.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05083.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05084.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(8935, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05085.rows), (8939, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05086.rows), (8946, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05087.rows), (8971, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05088.rows), (8974, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05089.rows), (8975, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05090.rows), (9018, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05091.rows), (9019, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05092.rows), (9020, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05093.rows), (9024, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05094.rows), (9085, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05095.rows), (9131, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05096.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05085.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05086.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05087.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05088.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05089.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05090.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05091.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05092.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05093.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05094.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05095.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05096.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(9132, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05097.rows), (9185, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05098.rows), (9199, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05099.rows), (9237, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05100.rows), (9239, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05101.rows), (9479, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05102.rows), (9574, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05103.rows), (9576, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05104.rows), (9722, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05105.rows), (9828, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05106.rows), (9829, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05107.rows), (9949, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05108.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05097.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05098.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05099.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05100.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05101.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05102.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05103.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05104.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05105.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05106.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05107.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05108.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(10194, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05109.rows), (10198, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05110.rows), (10199, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05111.rows), (10205, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05112.rows), (10207, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05113.rows), (10216, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05114.rows), (10239, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05115.rows), (10241, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05116.rows), (10242, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05117.rows), (10258, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05118.rows), (10281, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05119.rows), (10297, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05120.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05109.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05110.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05111.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05112.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05113.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05114.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05115.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05116.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05117.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05118.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05119.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05120.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(10300, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05121.rows), (10735, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05122.rows), (10954, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05123.rows), (10989, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05124.rows), (11156, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05125.rows), (11288, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05126.rows), (11455, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05127.rows), (11458, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05128.rows), (11461, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05129.rows), (11497, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05130.rows), (11552, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05131.rows), (11554, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05132.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05121.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05122.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05123.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05124.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05125.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05126.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05127.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05128.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05129.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05130.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05131.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05132.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(11556, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05133.rows), (11596, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05134.rows), (11625, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05135.rows), (11716, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05136.rows), (11723, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05137.rows), (11738, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05138.rows), (11845, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05139.rows), (11870, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05140.rows), (11872, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05141.rows), (11885, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05142.rows), (11895, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05143.rows), (11970, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05144.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05133.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05134.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05135.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05136.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05137.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05138.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05139.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05140.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05141.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05142.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05143.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05144.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(11972, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05145.rows), (11976, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05146.rows), (11984, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05147.rows), (12018, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05148.rows), (12051, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05149.rows), (12069, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05150.rows), (12073, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05151.rows), (12094, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05152.rows), (12095, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05153.rows), (12123, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05154.rows), (12272, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05155.rows), (12279, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05156.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05145.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05146.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05147.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05148.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05149.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05150.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05151.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05152.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05153.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05154.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05155.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05156.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(12309, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05157.rows), (12322, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05158.rows), (12391, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05159.rows), (12505, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05160.rows), (12644, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05161.rows), (13081, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05162.rows), (14118, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05163.rows), (14484, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05164.rows), (14571, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05165.rows), (14574, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05166.rows), (14577, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05167.rows), (14590, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05168.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05157.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05158.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05159.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05160.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05161.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05162.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05163.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05164.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05165.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05166.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05167.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05168.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(14599, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05169.rows), (14604, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05170.rows), (14632, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05171.rows), (14637, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05172.rows), (14640, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05173.rows), (14658, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05174.rows), (14677, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05175.rows), (14695, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05176.rows), (14716, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05177.rows), (14748, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05178.rows), (14825, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05179.rows), (14830, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05180.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05169.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05170.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05171.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05172.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05173.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05174.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05175.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05176.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05177.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05178.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05179.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05180.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(14941, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05181.rows), (14943, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05182.rows), (14955, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05183.rows), (14988, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05184.rows), (15015, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05185.rows), (15055, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05186.rows), (15092, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05187.rows), (15097, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05188.rows), (15099, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05189.rows), (15108, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05190.rows), (15115, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05191.rows), (15363, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05192.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05181.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05182.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05183.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05184.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05185.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05186.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05187.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05188.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05189.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05190.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05191.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05192.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(15364, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05193.rows), (15367, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05194.rows), (15397, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05195.rows), (15418, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05196.rows), (15440, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05197.rows), (15595, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05198.rows), (15690, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05199.rows), (15702, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05200.rows), (15708, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05201.rows), (15709, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05202.rows), (15755, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05203.rows), (15811, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05204.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05193.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05194.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05195.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05196.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05197.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05198.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05199.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05200.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05201.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05202.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05203.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05204.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(15837, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05205.rows), (15897, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05206.rows), (16029, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05207.rows), (16033, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05208.rows), (16072, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05209.rows), (16121, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05210.rows), (16128, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05211.rows), (16146, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05212.rows), (16650, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05213.rows), (16677, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05214.rows), (16689, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05215.rows), (16730, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05216.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05205.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05206.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05207.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05208.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05209.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05210.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05211.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05212.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05213.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05214.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05215.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05216.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(16859, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05217.rows), (17477, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05218.rows), (17696, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05219.rows), (17702, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05220.rows), (17834, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05221.rows), (17836, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05222.rows), (17844, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05223.rows), (17850, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05224.rows), (17858, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05225.rows), (17866, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05226.rows), (18259, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05227.rows), (18350, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05228.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05217.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05218.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05219.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05220.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05221.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05222.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05223.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05224.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05225.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05226.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05227.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05228.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(18414, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05229.rows), (18571, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05230.rows), (18679, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05231.rows), (18682, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05232.rows), (18691, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05233.rows), (18705, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05234.rows), (18830, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05235.rows), (18834, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05236.rows), (18837, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05237.rows), (18845, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05238.rows), (18846, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05239.rows), (18916, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05240.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05229.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05230.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05231.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05232.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05233.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05234.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05235.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05236.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05237.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05238.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05239.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05240.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(1384, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05241.rows), (1211, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05242.rows), (1261, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05243.rows), (1240, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05244.rows), (1114, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05245.rows), (1290, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05246.rows), (9032, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05247.rows), (8965, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05248.rows), (15861, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05249.rows), (8116, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05250.rows), (8584, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05251.rows), (14861, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05252.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05241.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05242.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05243.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05244.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05245.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05246.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05247.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05248.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05249.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05250.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05251.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05252.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(15062, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05253.rows), (15327, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05254.rows), (15382, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05255.rows), (15727, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05256.rows), (15774, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05257.rows), (15950, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05258.rows), (16023, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05259.rows), (16313, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05260.rows), (16634, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05261.rows), (16791, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05262.rows), (17698, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05263.rows), (17711, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05264.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05253.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05254.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05255.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05256.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05257.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05258.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05259.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05260.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05261.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05262.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05263.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05264.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(18538, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05265.rows), (18587, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05266.rows), (1814, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05267.rows), (1858, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05268.rows), (2783, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05269.rows), (3157, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05270.rows), (3161, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05271.rows), (3185, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05272.rows), (3302, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05273.rows), (4941, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05274.rows), (5029, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05275.rows), (5076, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05276.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05265.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05266.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05267.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05268.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05269.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05270.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05271.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05272.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05273.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05274.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05275.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05276.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(5251, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05277.rows), (5252, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05278.rows), (5481, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05279.rows), (5491, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05280.rows), (5636, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05281.rows), (5835, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05282.rows), (5864, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05283.rows), (6042, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05284.rows), (6774, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05285.rows), (6883, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05286.rows), (7132, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05287.rows), (7552, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05288.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05277.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05278.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05279.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05280.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05281.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05282.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05283.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05284.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05285.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05286.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05287.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05288.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(7677, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05289.rows), (7842, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05290.rows), (7845, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05291.rows), (7854, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05292.rows), (7961, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05293.rows), (7966, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05294.rows), (7969, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05295.rows), (12131, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05296.rows), (12380, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05297.rows), (12422, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05298.rows), (12435, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05299.rows), (12498, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05300.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05289.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05290.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05291.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05292.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05293.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05294.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05295.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05296.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05297.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05298.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05299.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05300.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(12500, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05301.rows), (12545, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05302.rows), (13047, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05303.rows), (16037, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05304.rows), (8938, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05305.rows), (9022, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05306.rows), (15041, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05307.rows), (15997, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05308.rows), (14944, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05309.rows), (8865, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05310.rows), (8876, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05311.rows), (14942, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05312.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05301.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05302.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05303.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05304.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05305.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05306.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05307.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05308.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05309.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05310.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05311.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05312.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(15602, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05313.rows), (16854, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05314.rows), (15842, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05315.rows), (15858, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05316.rows), (16729, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05317.rows), (8111, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05318.rows), (8137, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05319.rows), (8107, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05320.rows), (8724, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05321.rows), (8848, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05322.rows), (8857, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05323.rows), (8864, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05324.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05313.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05314.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05315.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05316.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05317.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05318.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05319.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05320.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05321.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05322.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05323.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05324.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(8883, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05325.rows), (8921, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05326.rows), (8922, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05327.rows), (8961, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05328.rows), (9012, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05329.rows), (9013, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05330.rows), (9015, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05331.rows), (10201, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05332.rows), (10209, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05333.rows), (10236, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05334.rows), (10264, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05335.rows), (13085, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05336.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05325.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05326.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05327.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05328.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05329.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05330.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05331.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05332.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05333.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05334.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05335.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05336.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(13530, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05337.rows), (14077, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05338.rows), (14102, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05339.rows), (14210, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05340.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05337.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05338.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05339.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05340.first_cover

end Group038

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ Group003.models)) ++ ((Group004.models ++ Group005.models) ++ (Group006.models ++ (Group007.models ++ Group008.models)))) ++ (((Group009.models ++ Group010.models) ++ (Group011.models ++ (Group012.models ++ Group013.models))) ++ ((Group014.models ++ Group015.models) ++ (Group016.models ++ (Group017.models ++ Group018.models))))) ++ ((((Group019.models ++ Group020.models) ++ (Group021.models ++ (Group022.models ++ Group023.models))) ++ ((Group024.models ++ Group025.models) ++ (Group026.models ++ (Group027.models ++ Group028.models)))) ++ (((Group029.models ++ Group030.models) ++ (Group031.models ++ (Group032.models ++ Group033.models))) ++ ((Group034.models ++ Group035.models) ++ (Group036.models ++ (Group037.models ++ Group038.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions Group003.dispositions)) (DispositionBank.append (DispositionBank.append Group004.dispositions Group005.dispositions) (DispositionBank.append Group006.dispositions (DispositionBank.append Group007.dispositions Group008.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group009.dispositions Group010.dispositions) (DispositionBank.append Group011.dispositions (DispositionBank.append Group012.dispositions Group013.dispositions))) (DispositionBank.append (DispositionBank.append Group014.dispositions Group015.dispositions) (DispositionBank.append Group016.dispositions (DispositionBank.append Group017.dispositions Group018.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group019.dispositions Group020.dispositions) (DispositionBank.append Group021.dispositions (DispositionBank.append Group022.dispositions Group023.dispositions))) (DispositionBank.append (DispositionBank.append Group024.dispositions Group025.dispositions) (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group029.dispositions Group030.dispositions) (DispositionBank.append Group031.dispositions (DispositionBank.append Group032.dispositions Group033.dispositions))) (DispositionBank.append (DispositionBank.append Group034.dispositions Group035.dispositions) (DispositionBank.append Group036.dispositions (DispositionBank.append Group037.dispositions Group038.dispositions))))))

theorem count : models.length = 460 := rfl

#print axioms complete
#print axioms count
end RankedCover04881To05341

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
