module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03857To03869
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03869To03881
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03881To03893
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03893To03905
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03905To03917
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03917To03929
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03929To03941
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03941To03953
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03953To03965
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03965To03977
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03977To03989
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03989To04001
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04001To04013
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04013To04025
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04025To04037
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04037To04049
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04049To04061
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04061To04073
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04073To04085
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04085To04097
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04097To04109
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04109To04121
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04121To04133
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04133To04145
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04145To04157
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04157To04169
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04169To04181
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04181To04193
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04193To04205
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04205To04217
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04217To04229
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04229To04241
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04241To04253
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04253To04265
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04265To04277
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04277To04289
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04289To04301
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04301To04313
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04313To04325
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04325To04337
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04337To04349
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04349To04361
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt04361To04369

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover03857To04369

namespace Group000

def models : List (Nat × Rows) := [(16347, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03857.rows), (16361, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03858.rows), (16368, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03859.rows), (16373, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03860.rows), (16375, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03861.rows), (16394, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03862.rows), (16396, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03863.rows), (16414, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03864.rows), (16418, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03865.rows), (16588, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03866.rows), (16645, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03867.rows), (16663, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03868.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03857.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03858.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03859.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03860.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03861.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03862.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03863.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03864.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03865.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03866.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03867.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03868.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(16709, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03869.rows), (16784, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03870.rows), (17159, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03871.rows), (17199, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03872.rows), (17211, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03873.rows), (17549, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03874.rows), (17587, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03875.rows), (17660, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03876.rows), (17707, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03877.rows), (18116, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03878.rows), (18133, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03879.rows), (18143, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03880.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03869.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03870.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03871.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03872.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03873.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03874.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03875.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03876.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03877.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03878.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03879.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03880.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(18170, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03881.rows), (18273, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03882.rows), (18302, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03883.rows), (18313, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03884.rows), (18606, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03885.rows), (18613, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03886.rows), (18701, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03887.rows), (18708, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03888.rows), (18717, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03889.rows), (76, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03890.rows), (79, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03891.rows), (90, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03892.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03881.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03882.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03883.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03884.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03885.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03886.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03887.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03888.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03889.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03890.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03891.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03892.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(93, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03893.rows), (102, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03894.rows), (113, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03895.rows), (205, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03896.rows), (209, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03897.rows), (211, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03898.rows), (218, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03899.rows), (220, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03900.rows), (221, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03901.rows), (228, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03902.rows), (248, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03903.rows), (365, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03904.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03893.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03894.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03895.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03896.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03897.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03898.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03899.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03900.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03901.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03902.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03903.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03904.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(366, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03905.rows), (371, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03906.rows), (376, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03907.rows), (380, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03908.rows), (480, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03909.rows), (1776, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03910.rows), (1790, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03911.rows), (1798, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03912.rows), (1801, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03913.rows), (1825, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03914.rows), (1826, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03915.rows), (1829, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03916.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03905.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03906.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03907.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03908.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03909.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03910.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03911.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03912.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03913.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03914.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03915.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03916.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(1835, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03917.rows), (1838, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03918.rows), (1839, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03919.rows), (1842, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03920.rows), (1845, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03921.rows), (1852, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03922.rows), (1855, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03923.rows), (1867, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03924.rows), (1870, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03925.rows), (1872, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03926.rows), (1899, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03927.rows), (1906, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03928.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03917.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03918.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03919.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03920.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03921.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03922.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03923.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03924.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03925.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03926.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03927.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03928.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(1920, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03929.rows), (1930, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03930.rows), (1935, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03931.rows), (1945, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03932.rows), (1965, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03933.rows), (1968, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03934.rows), (2027, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03935.rows), (2089, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03936.rows), (2133, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03937.rows), (2197, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03938.rows), (2232, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03939.rows), (2284, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03940.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03929.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03930.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03931.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03932.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03933.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03934.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03935.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03936.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03937.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03938.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03939.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03940.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(2359, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03941.rows), (2391, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03942.rows), (2392, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03943.rows), (2407, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03944.rows), (2761, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03945.rows), (2762, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03946.rows), (2769, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03947.rows), (2864, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03948.rows), (2865, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03949.rows), (2894, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03950.rows), (2895, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03951.rows), (3013, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03952.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03941.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03942.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03943.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03944.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03945.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03946.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03947.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03948.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03949.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03950.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03951.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03952.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(3014, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03953.rows), (3015, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03954.rows), (3021, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03955.rows), (3024, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03956.rows), (3038, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03957.rows), (3039, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03958.rows), (3149, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03959.rows), (3150, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03960.rows), (3151, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03961.rows), (3154, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03962.rows), (3194, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03963.rows), (3195, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03964.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03953.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03954.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03955.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03956.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03957.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03958.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03959.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03960.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03961.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03962.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03963.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03964.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(3300, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03965.rows), (3306, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03966.rows), (3316, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03967.rows), (3322, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03968.rows), (3491, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03969.rows), (3691, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03970.rows), (3763, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03971.rows), (3780, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03972.rows), (3948, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03973.rows), (4167, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03974.rows), (4199, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03975.rows), (4211, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03976.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03965.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03966.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03967.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03968.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03969.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03970.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03971.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03972.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03973.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03974.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03975.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03976.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(4464, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03977.rows), (4488, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03978.rows), (4492, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03979.rows), (4498, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03980.rows), (4515, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03981.rows), (4534, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03982.rows), (4683, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03983.rows), (4684, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03984.rows), (4688, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03985.rows), (4692, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03986.rows), (4694, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03987.rows), (4745, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03988.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03977.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03978.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03979.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03980.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03981.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03982.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03983.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03984.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03985.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03986.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03987.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03988.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(4746, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03989.rows), (4753, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03990.rows), (4797, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03991.rows), (4871, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03992.rows), (4872, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03993.rows), (4873, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03994.rows), (4878, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03995.rows), (4879, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03996.rows), (4883, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03997.rows), (4885, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03998.rows), (4890, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03999.rows), (4906, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04000.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03989.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03990.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03991.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03992.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03993.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03994.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03995.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03996.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03997.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03998.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03999.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04000.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(4923, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04001.rows), (4924, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04002.rows), (4967, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04003.rows), (4968, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04004.rows), (4969, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04005.rows), (4971, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04006.rows), (4977, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04007.rows), (4998, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04008.rows), (5013, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04009.rows), (5024, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04010.rows), (5027, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04011.rows), (5028, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04012.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04001.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04002.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04003.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04004.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04005.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04006.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04007.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04008.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04009.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04010.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04011.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04012.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(5031, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04013.rows), (5052, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04014.rows), (5054, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04015.rows), (5058, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04016.rows), (5074, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04017.rows), (5101, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04018.rows), (5102, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04019.rows), (5109, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04020.rows), (5127, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04021.rows), (5153, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04022.rows), (5156, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04023.rows), (5184, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04024.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04013.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04014.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04015.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04016.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04017.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04018.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04019.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04020.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04021.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04022.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04023.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04024.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(5218, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04025.rows), (5237, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04026.rows), (5245, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04027.rows), (5261, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04028.rows), (5287, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04029.rows), (5315, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04030.rows), (5327, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04031.rows), (5333, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04032.rows), (5347, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04033.rows), (5482, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04034.rows), (5485, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04035.rows), (5496, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04036.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04025.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04026.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04027.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04028.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04029.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04030.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04031.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04032.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04033.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04034.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04035.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04036.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(5529, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04037.rows), (5579, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04038.rows), (5631, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04039.rows), (5635, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04040.rows), (5651, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04041.rows), (5685, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04042.rows), (5828, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04043.rows), (5829, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04044.rows), (6004, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04045.rows), (6024, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04046.rows), (6135, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04047.rows), (6137, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04048.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04037.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04038.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04039.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04040.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04041.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04042.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04043.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04044.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04045.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04046.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04047.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04048.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(6186, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04049.rows), (6829, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04050.rows), (11481, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04051.rows), (11483, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04052.rows), (11484, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04053.rows), (11486, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04054.rows), (11489, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04055.rows), (11504, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04056.rows), (11514, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04057.rows), (11567, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04058.rows), (11569, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04059.rows), (11570, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04060.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04049.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04050.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04051.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04052.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04053.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04054.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04055.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04056.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04057.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04058.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04059.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04060.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(11572, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04061.rows), (11574, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04062.rows), (11575, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04063.rows), (11580, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04064.rows), (11593, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04065.rows), (11605, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04066.rows), (11606, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04067.rows), (11607, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04068.rows), (11623, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04069.rows), (11624, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04070.rows), (11636, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04071.rows), (11637, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04072.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04061.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04062.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04063.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04064.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04065.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04066.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04067.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04068.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04069.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04070.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04071.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04072.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(11639, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04073.rows), (11643, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04074.rows), (11649, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04075.rows), (11672, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04076.rows), (11674, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04077.rows), (11682, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04078.rows), (11704, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04079.rows), (11707, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04080.rows), (11709, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04081.rows), (11718, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04082.rows), (11736, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04083.rows), (11758, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04084.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04073.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04074.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04075.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04076.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04077.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04078.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04079.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04080.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04081.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04082.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04083.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04084.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(11772, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04085.rows), (11789, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04086.rows), (12430, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04087.rows), (10251, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04088.rows), (9280, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04089.rows), (14905, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04090.rows), (8727, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04091.rows), (7141, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04092.rows), (9003, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04093.rows), (9140, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04094.rows), (9243, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04095.rows), (10567, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04096.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04085.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04086.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04087.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04088.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04089.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04090.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04091.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04092.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04093.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04094.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04095.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04096.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(10959, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04097.rows), (11155, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04098.rows), (12737, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04099.rows), (12738, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04100.rows), (12776, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04101.rows), (12812, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04102.rows), (13215, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04103.rows), (13363, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04104.rows), (13622, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04105.rows), (13968, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04106.rows), (14060, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04107.rows), (14067, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04108.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04097.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04098.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04099.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04100.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04101.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04102.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04103.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04104.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04105.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04106.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04107.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04108.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(14330, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04109.rows), (14701, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04110.rows), (14735, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04111.rows), (14771, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04112.rows), (14773, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04113.rows), (14814, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04114.rows), (15064, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04115.rows), (15140, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04116.rows), (16348, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04117.rows), (16395, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04118.rows), (16695, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04119.rows), (16789, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04120.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04109.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04110.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04111.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04112.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04113.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04114.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04115.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04116.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04117.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04118.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04119.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04120.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(17564, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04121.rows), (18253, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04122.rows), (18256, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04123.rows), (18544, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04124.rows), (9000, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04125.rows), (18855, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04126.rows), (9053, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04127.rows), (18856, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04128.rows), (8134, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04129.rows), (8152, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04130.rows), (9481, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04131.rows), (10332, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04132.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04121.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04122.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04123.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04124.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04125.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04126.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04127.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04128.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04129.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04130.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04131.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04132.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(16087, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04133.rows), (14328, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04134.rows), (14720, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04135.rows), (14994, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04136.rows), (17771, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04137.rows), (8144, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04138.rows), (1765, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04139.rows), (2497, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04140.rows), (2502, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04141.rows), (2507, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04142.rows), (2508, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04143.rows), (3182, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04144.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04133.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04134.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04135.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04136.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04137.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04138.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04139.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04140.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04141.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04142.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04143.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04144.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(3189, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04145.rows), (3193, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04146.rows), (3313, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04147.rows), (3315, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04148.rows), (3690, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04149.rows), (3753, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04150.rows), (3790, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04151.rows), (3791, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04152.rows), (3804, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04153.rows), (3918, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04154.rows), (3979, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04155.rows), (4090, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04156.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04145.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04146.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04147.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04148.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04149.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04150.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04151.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04152.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04153.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04154.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04155.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04156.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(4174, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04157.rows), (4263, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04158.rows), (4462, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04159.rows), (4467, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04160.rows), (4484, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04161.rows), (4514, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04162.rows), (4540, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04163.rows), (5161, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04164.rows), (5249, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04165.rows), (5343, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04166.rows), (5544, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04167.rows), (5740, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04168.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04157.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04158.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04159.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04160.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04161.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04162.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04163.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04164.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04165.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04166.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04167.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04168.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(5840, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04169.rows), (6154, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04170.rows), (6277, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04171.rows), (6300, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04172.rows), (6321, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04173.rows), (6372, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04174.rows), (6374, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04175.rows), (7859, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04176.rows), (7888, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04177.rows), (8092, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04178.rows), (8143, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04179.rows), (8145, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04180.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04169.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04170.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04171.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04172.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04173.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04174.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04175.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04176.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04177.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04178.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04179.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04180.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(8153, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04181.rows), (8154, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04182.rows), (8180, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04183.rows), (8445, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04184.rows), (8583, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04185.rows), (8894, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04186.rows), (8903, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04187.rows), (8918, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04188.rows), (8936, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04189.rows), (8945, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04190.rows), (8987, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04191.rows), (8991, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04192.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04181.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04182.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04183.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04184.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04185.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04186.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04187.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04188.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04189.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04190.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04191.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04192.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(9006, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04193.rows), (9029, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04194.rows), (9034, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04195.rows), (9095, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04196.rows), (9142, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04197.rows), (9177, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04198.rows), (9186, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04199.rows), (9187, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04200.rows), (9189, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04201.rows), (9228, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04202.rows), (9242, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04203.rows), (9276, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04204.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04193.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04194.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04195.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04196.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04197.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04198.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04199.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04200.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04201.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04202.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04203.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04204.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(9278, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04205.rows), (9288, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04206.rows), (9306, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04207.rows), (9346, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04208.rows), (9487, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04209.rows), (9497, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04210.rows), (9586, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04211.rows), (9590, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04212.rows), (9591, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04213.rows), (9593, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04214.rows), (9679, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04215.rows), (9721, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04216.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04205.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04206.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04207.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04208.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04209.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04210.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04211.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04212.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04213.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04214.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04215.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04216.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(9728, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04217.rows), (9729, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04218.rows), (9730, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04219.rows), (9735, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04220.rows), (9740, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04221.rows), (9836, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04222.rows), (9837, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04223.rows), (9845, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04224.rows), (10219, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04225.rows), (10220, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04226.rows), (10222, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04227.rows), (10244, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04228.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04217.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04218.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04219.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04220.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04221.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04222.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04223.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04224.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04225.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04226.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04227.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04228.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(10266, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04229.rows), (10277, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04230.rows), (10290, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04231.rows), (10311, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04232.rows), (10326, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04233.rows), (10356, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04234.rows), (10441, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04235.rows), (10552, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04236.rows), (10739, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04237.rows), (10859, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04238.rows), (11015, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04239.rows), (11078, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04240.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04229.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04230.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04231.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04232.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04233.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04234.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04235.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04236.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04237.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04238.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04239.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04240.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(11083, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04241.rows), (11093, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04242.rows), (11159, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04243.rows), (11243, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04244.rows), (11317, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04245.rows), (11359, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04246.rows), (11812, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04247.rows), (12176, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04248.rows), (12317, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04249.rows), (12451, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04250.rows), (12640, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04251.rows), (12698, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04252.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04241.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04242.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04243.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04244.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04245.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04246.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04247.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04248.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04249.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04250.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04251.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04252.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(12772, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04253.rows), (12935, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04254.rows), (12987, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04255.rows), (13122, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04256.rows), (13138, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04257.rows), (13168, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04258.rows), (13364, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04259.rows), (13433, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04260.rows), (13532, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04261.rows), (13582, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04262.rows), (13634, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04263.rows), (13724, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04264.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04253.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04254.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04255.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04256.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04257.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04258.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04259.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04260.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04261.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04262.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04263.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04264.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(14147, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04265.rows), (14155, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04266.rows), (14159, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04267.rows), (14168, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04268.rows), (14171, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04269.rows), (14188, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04270.rows), (14192, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04271.rows), (14193, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04272.rows), (14214, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04273.rows), (14217, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04274.rows), (14219, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04275.rows), (14251, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04276.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04265.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04266.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04267.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04268.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04269.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04270.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04271.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04272.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04273.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04274.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04275.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04276.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(14284, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04277.rows), (14288, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04278.rows), (14292, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04279.rows), (14349, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04280.rows), (14354, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04281.rows), (14411, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04282.rows), (14588, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04283.rows), (14634, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04284.rows), (14670, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04285.rows), (14697, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04286.rows), (14700, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04287.rows), (14719, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04288.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04277.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04278.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04279.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04280.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04281.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04282.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04283.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04284.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04285.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04286.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04287.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04288.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(14769, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04289.rows), (14846, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04290.rows), (14880, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04291.rows), (14946, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04292.rows), (14947, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04293.rows), (14951, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04294.rows), (14964, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04295.rows), (14981, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04296.rows), (14999, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04297.rows), (15006, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04298.rows), (15007, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04299.rows), (15008, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04300.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04289.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04290.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04291.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04292.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04293.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04294.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04295.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04296.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04297.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04298.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04299.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04300.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(15013, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04301.rows), (15018, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04302.rows), (15035, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04303.rows), (15047, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04304.rows), (15058, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04305.rows), (15059, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04306.rows), (15073, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04307.rows), (15075, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04308.rows), (15081, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04309.rows), (15088, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04310.rows), (15117, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04311.rows), (15137, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04312.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04301.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04302.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04303.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04304.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04305.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04306.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04307.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04308.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04309.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04310.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04311.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04312.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(15436, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04313.rows), (15601, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04314.rows), (15644, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04315.rows), (15719, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04316.rows), (15756, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04317.rows), (15789, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04318.rows), (15833, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04319.rows), (15926, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04320.rows), (15966, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04321.rows), (16010, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04322.rows), (16016, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04323.rows), (16061, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04324.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04313.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04314.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04315.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04316.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04317.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04318.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04319.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04320.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04321.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04322.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04323.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04324.first_cover

end Group038

namespace Group039

def models : List (Nat × Rows) := [(16114, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04325.rows), (16359, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04326.rows), (16360, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04327.rows), (16370, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04328.rows), (16371, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04329.rows), (16392, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04330.rows), (16417, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04331.rows), (16596, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04332.rows), (16633, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04333.rows), (16642, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04334.rows), (16644, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04335.rows), (16660, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04336.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04325.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04326.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04327.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04328.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04329.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04330.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04331.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04332.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04333.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04334.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04335.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04336.first_cover

end Group039

namespace Group040

def models : List (Nat × Rows) := [(16678, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04337.rows), (16705, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04338.rows), (16773, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04339.rows), (16786, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04340.rows), (16790, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04341.rows), (17143, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04342.rows), (17153, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04343.rows), (17238, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04344.rows), (17557, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04345.rows), (17575, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04346.rows), (17642, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04347.rows), (17769, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04348.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04337.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04338.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04339.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04340.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04341.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04342.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04343.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04344.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04345.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04346.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04347.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04348.first_cover

end Group040

namespace Group041

def models : List (Nat × Rows) := [(17880, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04349.rows), (18126, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04350.rows), (18135, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04351.rows), (18204, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04352.rows), (18543, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04353.rows), (18621, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04354.rows), (18628, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04355.rows), (18689, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04356.rows), (18694, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04357.rows), (18695, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04358.rows), (18698, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04359.rows), (18710, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04360.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04349.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04350.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04351.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04352.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04353.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04354.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04355.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04356.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04357.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04358.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04359.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04360.first_cover

end Group041

namespace Group042

def models : List (Nat × Rows) := [(18713, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04361.rows), (18716, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04362.rows), (18738, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04363.rows), (9200, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04364.rows), (8131, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04365.rows), (16045, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04366.rows), (16157, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04367.rows), (18849, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04368.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04361.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04362.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04363.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04364.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04365.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04366.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04367.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart04368.first_cover

end Group042

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models)))) ++ (((Group010.models ++ Group011.models) ++ (Group012.models ++ (Group013.models ++ Group014.models))) ++ ((Group015.models ++ (Group016.models ++ Group017.models)) ++ (Group018.models ++ (Group019.models ++ Group020.models))))) ++ ((((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models))) ++ ((Group026.models ++ (Group027.models ++ Group028.models)) ++ (Group029.models ++ (Group030.models ++ Group031.models)))) ++ (((Group032.models ++ Group033.models) ++ (Group034.models ++ (Group035.models ++ Group036.models))) ++ ((Group037.models ++ (Group038.models ++ Group039.models)) ++ (Group040.models ++ (Group041.models ++ Group042.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions (DispositionBank.append Group013.dispositions Group014.dispositions))) (DispositionBank.append (DispositionBank.append Group015.dispositions (DispositionBank.append Group016.dispositions Group017.dispositions)) (DispositionBank.append Group018.dispositions (DispositionBank.append Group019.dispositions Group020.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions))) (DispositionBank.append (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)) (DispositionBank.append Group029.dispositions (DispositionBank.append Group030.dispositions Group031.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group032.dispositions Group033.dispositions) (DispositionBank.append Group034.dispositions (DispositionBank.append Group035.dispositions Group036.dispositions))) (DispositionBank.append (DispositionBank.append Group037.dispositions (DispositionBank.append Group038.dispositions Group039.dispositions)) (DispositionBank.append Group040.dispositions (DispositionBank.append Group041.dispositions Group042.dispositions))))))

theorem count : models.length = 512 := rfl

#print axioms complete
#print axioms count
end RankedCover03857To04369

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
