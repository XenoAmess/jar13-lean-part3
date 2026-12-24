module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12179To12191
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12191To12203
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12203To12215
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12215To12227
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12227To12239
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12239To12251
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12251To12263
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12263To12275
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12275To12287
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12287To12299
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12299To12311
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12311To12323
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12323To12335
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12335To12347
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12347To12359
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12359To12371
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12371To12383
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12383To12395
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12395To12407
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12407To12419
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12419To12431
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12431To12443
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12443To12455
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12455To12467
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12467To12479
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12479To12491
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12491To12503
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12503To12515
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12515To12527
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12527To12539
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12539To12551
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12551To12563
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12563To12575
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12575To12587
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12587To12599
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12599To12611
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12611To12623
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12623To12635
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12635To12647
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12647To12659
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12659To12671
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12671To12683
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt12683To12691

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover12179To12691

namespace Group000

def models : List (Nat × Rows) := [(4399, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12179.rows), (11120, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12180.rows), (2863, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12181.rows), (13479, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12182.rows), (5710, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12183.rows), (7308, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12184.rows), (14000, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12185.rows), (14042, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12186.rows), (6957, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12187.rows), (6988, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12188.rows), (14047, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12189.rows), (7947, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12190.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12179.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12180.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12181.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12182.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12183.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12184.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12185.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12186.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12187.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12188.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12189.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12190.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(14005, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12191.rows), (6206, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12192.rows), (1940, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12193.rows), (1958, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12194.rows), (2289, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12195.rows), (2706, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12196.rows), (3777, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12197.rows), (4033, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12198.rows), (4567, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12199.rows), (4577, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12200.rows), (6156, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12201.rows), (1961, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12202.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12191.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12192.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12193.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12194.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12195.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12196.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12197.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12198.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12199.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12200.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12201.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12202.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(1966, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12203.rows), (2144, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12204.rows), (6237, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12205.rows), (245, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12206.rows), (3326, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12207.rows), (4030, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12208.rows), (4264, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12209.rows), (4405, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12210.rows), (4593, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12211.rows), (6177, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12212.rows), (5450, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12213.rows), (5509, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12214.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12203.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12204.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12205.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12206.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12207.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12208.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12209.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12210.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12211.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12212.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12213.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12214.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(6259, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12215.rows), (13804, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12216.rows), (2412, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12217.rows), (3361, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12218.rows), (4015, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12219.rows), (4209, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12220.rows), (4219, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12221.rows), (4226, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12222.rows), (4311, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12223.rows), (17351, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12224.rows), (4256, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12225.rows), (5443, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12226.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12215.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12216.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12217.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12218.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12219.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12220.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12221.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12222.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12223.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12224.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12225.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12226.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(5643, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12227.rows), (5645, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12228.rows), (5466, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12229.rows), (13702, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12230.rows), (9907, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12231.rows), (9803, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12232.rows), (8533, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12233.rows), (5660, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12234.rows), (5916, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12235.rows), (11585, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12236.rows), (11820, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12237.rows), (12562, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12238.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12227.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12228.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12229.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12230.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12231.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12232.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12233.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12234.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12235.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12236.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12237.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12238.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(2813, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12239.rows), (2833, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12240.rows), (6209, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12241.rows), (4721, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12242.rows), (4724, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12243.rows), (10816, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12244.rows), (10817, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12245.rows), (4719, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12246.rows), (4740, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12247.rows), (2043, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12248.rows), (2163, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12249.rows), (3556, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12250.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12239.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12240.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12241.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12242.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12243.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12244.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12245.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12246.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12247.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12248.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12249.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12250.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(4750, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12251.rows), (15857, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12252.rows), (5322, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12253.rows), (7593, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12254.rows), (1757, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12255.rows), (1761, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12256.rows), (1766, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12257.rows), (12267, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12258.rows), (18083, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12259.rows), (18104, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12260.rows), (6080, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12261.rows), (3492, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12262.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12251.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12252.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12253.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12254.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12255.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12256.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12257.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12258.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12259.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12260.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12261.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12262.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(3687, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12263.rows), (3688, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12264.rows), (3713, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12265.rows), (2568, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12266.rows), (2820, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12267.rows), (3682, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12268.rows), (4190, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12269.rows), (4345, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12270.rows), (4366, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12271.rows), (4378, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12272.rows), (4387, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12273.rows), (13527, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12274.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12263.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12264.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12265.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12266.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12267.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12268.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12269.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12270.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12271.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12272.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12273.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12274.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(10007, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12275.rows), (17316, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12276.rows), (10021, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12277.rows), (10022, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12278.rows), (13245, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12279.rows), (13250, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12280.rows), (2765, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12281.rows), (2845, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12282.rows), (2989, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12283.rows), (3270, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12284.rows), (3400, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12285.rows), (3502, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12286.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12275.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12276.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12277.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12278.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12279.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12280.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12281.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12282.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12283.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12284.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12285.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12286.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(3540, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12287.rows), (3578, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12288.rows), (3735, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12289.rows), (3959, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12290.rows), (3980, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12291.rows), (4153, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12292.rows), (4194, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12293.rows), (4395, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12294.rows), (4402, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12295.rows), (4420, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12296.rows), (13333, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12297.rows), (17354, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12298.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12287.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12288.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12289.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12290.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12291.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12292.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12293.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12294.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12295.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12296.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12297.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12298.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(13258, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12299.rows), (17287, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12300.rows), (4742, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12301.rows), (4775, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12302.rows), (4808, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12303.rows), (4903, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12304.rows), (5132, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12305.rows), (5253, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12306.rows), (5263, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12307.rows), (5453, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12308.rows), (5454, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12309.rows), (5504, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12310.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12299.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12300.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12301.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12302.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12303.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12304.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12305.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12306.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12307.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12308.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12309.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12310.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(5583, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12311.rows), (5590, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12312.rows), (5606, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12313.rows), (5662, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12314.rows), (5784, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12315.rows), (5808, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12316.rows), (5809, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12317.rows), (5901, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12318.rows), (5902, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12319.rows), (5975, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12320.rows), (5989, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12321.rows), (5992, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12322.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12311.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12312.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12313.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12314.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12315.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12316.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12317.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12318.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12319.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12320.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12321.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12322.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(7281, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12323.rows), (9081, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12324.rows), (9166, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12325.rows), (10532, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12326.rows), (10578, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12327.rows), (10697, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12328.rows), (10791, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12329.rows), (11525, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12330.rows), (15795, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12331.rows), (17948, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12332.rows), (2909, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12333.rows), (4012, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12334.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12323.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12324.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12325.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12326.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12327.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12328.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12329.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12330.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12331.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12332.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12333.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12334.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(4223, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12335.rows), (10034, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12336.rows), (13441, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12337.rows), (17415, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12338.rows), (4770, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12339.rows), (5306, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12340.rows), (5349, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12341.rows), (5461, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12342.rows), (5468, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12343.rows), (5527, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12344.rows), (5603, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12345.rows), (5647, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12346.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12335.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12336.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12337.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12338.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12339.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12340.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12341.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12342.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12343.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12344.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12345.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12346.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(5668, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12347.rows), (5865, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12348.rows), (6064, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12349.rows), (6524, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12350.rows), (6552, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12351.rows), (7131, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12352.rows), (11067, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12353.rows), (11235, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12354.rows), (11539, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12355.rows), (11897, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12356.rows), (11903, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12357.rows), (11908, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12358.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12347.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12348.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12349.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12350.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12351.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12352.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12353.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12354.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12355.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12356.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12357.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12358.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(12115, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12359.rows), (12412, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12360.rows), (13749, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12361.rows), (14008, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12362.rows), (17196, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12363.rows), (17807, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12364.rows), (5068, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12365.rows), (5515, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12366.rows), (6484, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12367.rows), (6529, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12368.rows), (7501, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12369.rows), (7658, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12370.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12359.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12360.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12361.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12362.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12363.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12364.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12365.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12366.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12367.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12368.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12369.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12370.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(11453, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12371.rows), (11536, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12372.rows), (11920, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12373.rows), (12005, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12374.rows), (12434, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12375.rows), (12439, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12376.rows), (3481, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12377.rows), (2739, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12378.rows), (2748, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12379.rows), (2752, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12380.rows), (2811, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12381.rows), (2923, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12382.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12371.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12372.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12373.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12374.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12375.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12376.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12377.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12378.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12379.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12380.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12381.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12382.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(13512, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12383.rows), (17310, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12384.rows), (2831, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12385.rows), (2862, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12386.rows), (3430, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12387.rows), (3614, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12388.rows), (8347, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12389.rows), (8716, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12390.rows), (8798, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12391.rows), (10846, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12392.rows), (13486, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12393.rows), (13488, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12394.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12383.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12384.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12385.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12386.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12387.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12388.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12389.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12390.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12391.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12392.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12393.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12394.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(17200, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12395.rows), (17232, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12396.rows), (4784, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12397.rows), (5051, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12398.rows), (5259, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12399.rows), (7042, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12400.rows), (7303, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12401.rows), (7344, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12402.rows), (7426, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12403.rows), (7434, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12404.rows), (7473, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12405.rows), (7488, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12406.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12395.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12396.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12397.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12398.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12399.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12400.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12401.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12402.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12403.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12404.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12405.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12406.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(7536, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12407.rows), (7547, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12408.rows), (7702, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12409.rows), (7717, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12410.rows), (7874, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12411.rows), (7877, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12412.rows), (7978, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12413.rows), (10619, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12414.rows), (11108, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12415.rows), (11275, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12416.rows), (12856, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12417.rows), (12875, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12418.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12407.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12408.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12409.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12410.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12411.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12412.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12413.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12414.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12415.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12416.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12417.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12418.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(12880, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12419.rows), (13818, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12420.rows), (13840, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12421.rows), (15669, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12422.rows), (18241, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12423.rows), (4338, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12424.rows), (8468, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12425.rows), (8474, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12426.rows), (10800, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12427.rows), (17482, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12428.rows), (4829, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12429.rows), (5540, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12430.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12419.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12420.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12421.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12422.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12423.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12424.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12425.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12426.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12427.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12428.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12429.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12430.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(6560, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12431.rows), (6646, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12432.rows), (6669, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12433.rows), (6944, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12434.rows), (6970, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12435.rows), (6997, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12436.rows), (7327, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12437.rows), (7332, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12438.rows), (7706, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12439.rows), (7765, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12440.rows), (7933, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12441.rows), (12187, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12442.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12431.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12432.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12433.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12434.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12435.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12436.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12437.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12438.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12439.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12440.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12441.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12442.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(12537, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12443.rows), (12570, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12444.rows), (12587, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12445.rows), (13575, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12446.rows), (13690, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12447.rows), (13869, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12448.rows), (14017, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12449.rows), (2954, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12450.rows), (6476, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12451.rows), (6654, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12452.rows), (6892, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12453.rows), (6978, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12454.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12443.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12444.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12445.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12446.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12447.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12448.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12449.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12450.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12451.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12452.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12453.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12454.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(7916, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12455.rows), (7967, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12456.rows), (8805, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12457.rows), (12223, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12458.rows), (12240, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12459.rows), (12369, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12460.rows), (12413, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12461.rows), (12620, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12462.rows), (12762, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12463.rows), (12769, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12464.rows), (18244, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12465.rows), (3787, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12466.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12455.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12456.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12457.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12458.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12459.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12460.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12461.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12462.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12463.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12464.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12465.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12466.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(6306, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12467.rows), (2091, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12468.rows), (2224, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12469.rows), (4203, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12470.rows), (11964, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12471.rows), (6219, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12472.rows), (3974, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12473.rows), (4086, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12474.rows), (4551, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12475.rows), (4568, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12476.rows), (6251, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12477.rows), (3798, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12478.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12467.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12468.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12469.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12470.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12471.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12472.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12473.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12474.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12475.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12476.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12477.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12478.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(3832, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12479.rows), (4084, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12480.rows), (12449, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12481.rows), (4173, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12482.rows), (11344, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12483.rows), (13284, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12484.rows), (5171, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12485.rows), (7323, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12486.rows), (11038, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12487.rows), (11129, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12488.rows), (11627, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12489.rows), (17384, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12490.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12479.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12480.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12481.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12482.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12483.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12484.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12485.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12486.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12487.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12488.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12489.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12490.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(7113, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12491.rows), (7336, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12492.rows), (7343, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12493.rows), (11130, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12494.rows), (11987, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12495.rows), (12084, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12496.rows), (12097, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12497.rows), (12103, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12498.rows), (12366, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12499.rows), (12410, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12500.rows), (6893, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12501.rows), (12207, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12502.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12491.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12492.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12493.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12494.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12495.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12496.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12497.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12498.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12499.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12500.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12501.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12502.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(12274, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12503.rows), (12280, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12504.rows), (3769, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12505.rows), (4447, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12506.rows), (6252, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12507.rows), (5525, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12508.rows), (1732, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12509.rows), (1738, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12510.rows), (14410, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12511.rows), (2705, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12512.rows), (2704, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12513.rows), (2755, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12514.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12503.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12504.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12505.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12506.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12507.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12508.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12509.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12510.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12511.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12512.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12513.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12514.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(13480, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12515.rows), (7526, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12516.rows), (7875, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12517.rows), (7339, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12518.rows), (7346, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12519.rows), (7985, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12520.rows), (7555, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12521.rows), (10466, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12522.rows), (10481, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12523.rows), (10519, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12524.rows), (10809, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12525.rows), (7595, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12526.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12515.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12516.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12517.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12518.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12519.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12520.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12521.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12522.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12523.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12524.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12525.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12526.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(17262, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12527.rows), (3124, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12528.rows), (3859, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12529.rows), (9648, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12530.rows), (3385, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12531.rows), (7542, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12532.rows), (9686, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12533.rows), (10544, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12534.rows), (12185, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12535.rows), (12576, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12536.rows), (12450, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12537.rows), (3684, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12538.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12527.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12528.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12529.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12530.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12531.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12532.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12533.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12534.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12535.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12536.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12537.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12538.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(3495, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12539.rows), (3679, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12540.rows), (3681, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12541.rows), (3501, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12542.rows), (15853, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12543.rows), (2805, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12544.rows), (18097, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12545.rows), (13957, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12546.rows), (6091, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12547.rows), (7602, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12548.rows), (11996, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12549.rows), (13893, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12550.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12539.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12540.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12541.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12542.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12543.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12544.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12545.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12546.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12547.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12548.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12549.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12550.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(4114, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12551.rows), (13947, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12552.rows), (9791, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12553.rows), (4392, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12554.rows), (2699, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12555.rows), (2702, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12556.rows), (3036, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12557.rows), (13330, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12558.rows), (4779, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12559.rows), (7079, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12560.rows), (7206, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12561.rows), (2973, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12562.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12551.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12552.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12553.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12554.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12555.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12556.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12557.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12558.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12559.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12560.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12561.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12562.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(6850, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12563.rows), (12035, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12564.rows), (12062, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12565.rows), (12295, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12566.rows), (6840, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12567.rows), (7917, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12568.rows), (12396, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12569.rows), (6204, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12570.rows), (4001, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12571.rows), (4025, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12572.rows), (4558, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12573.rows), (1816, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12574.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12563.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12564.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12565.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12566.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12567.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12568.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12569.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12570.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12571.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12572.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12573.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12574.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(1818, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12575.rows), (4221, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12576.rows), (4276, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12577.rows), (4544, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12578.rows), (5158, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12579.rows), (5653, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12580.rows), (6233, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12581.rows), (11436, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12582.rows), (3048, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12583.rows), (5487, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12584.rows), (8752, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12585.rows), (11439, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12586.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12575.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12576.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12577.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12578.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12579.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12580.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12581.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12582.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12583.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12584.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12585.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12586.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(8404, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12587.rows), (8527, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12588.rows), (2918, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12589.rows), (10806, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12590.rows), (4337, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12591.rows), (13032, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12592.rows), (3915, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12593.rows), (3917, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12594.rows), (4452, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12595.rows), (6196, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12596.rows), (2924, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12597.rows), (6226, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12598.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12587.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12588.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12589.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12590.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12591.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12592.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12593.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12594.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12595.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12596.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12597.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12598.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(4781, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12599.rows), (3714, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12600.rows), (3723, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12601.rows), (3724, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12602.rows), (3913, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12603.rows), (3334, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12604.rows), (3778, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12605.rows), (4044, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12606.rows), (4066, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12607.rows), (4078, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12608.rows), (3401, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12609.rows), (4293, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12610.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12599.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12600.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12601.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12602.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12603.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12604.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12605.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12606.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12607.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12608.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12609.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12610.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(4425, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12611.rows), (5851, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12612.rows), (16104, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12613.rows), (16155, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12614.rows), (18181, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12615.rows), (5336, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12616.rows), (5519, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12617.rows), (3105, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12618.rows), (4675, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12619.rows), (3884, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12620.rows), (2859, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12621.rows), (4367, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12622.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12611.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12612.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12613.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12614.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12615.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12616.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12617.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12618.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12619.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12620.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12621.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12622.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(4376, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12623.rows), (8600, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12624.rows), (13249, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12625.rows), (13257, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12626.rows), (4154, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12627.rows), (4704, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12628.rows), (5869, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12629.rows), (7200, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12630.rows), (7460, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12631.rows), (17270, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12632.rows), (17507, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12633.rows), (4699, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12634.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12623.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12624.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12625.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12626.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12627.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12628.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12629.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12630.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12631.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12632.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12633.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12634.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(5290, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12635.rows), (6657, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12636.rows), (6958, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12637.rows), (7576, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12638.rows), (7827, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12639.rows), (12542, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12640.rows), (16099, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12641.rows), (11125, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12642.rows), (11131, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12643.rows), (11292, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12644.rows), (11295, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12645.rows), (11398, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12646.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12635.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12636.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12637.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12638.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12639.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12640.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12641.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12642.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12643.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12644.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12645.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12646.first_cover

end Group038

namespace Group039

def models : List (Nat × Rows) := [(13515, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12647.rows), (13516, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12648.rows), (9874, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12649.rows), (2736, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12650.rows), (2906, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12651.rows), (3673, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12652.rows), (4150, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12653.rows), (4159, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12654.rows), (4375, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12655.rows), (10004, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12656.rows), (9994, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12657.rows), (2844, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12658.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12647.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12648.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12649.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12650.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12651.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12652.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12653.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12654.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12655.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12656.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12657.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12658.first_cover

end Group039

namespace Group040

def models : List (Nat × Rows) := [(3144, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12659.rows), (4148, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12660.rows), (4353, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12661.rows), (18646, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12662.rows), (10726, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12663.rows), (10837, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12664.rows), (4737, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12665.rows), (5180, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12666.rows), (5765, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12667.rows), (7208, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12668.rows), (7368, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12669.rows), (10714, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12670.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12659.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12660.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12661.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12662.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12663.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12664.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12665.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12666.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12667.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12668.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12669.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12670.first_cover

end Group040

namespace Group041

def models : List (Nat × Rows) := [(11340, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12671.rows), (11463, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12672.rows), (1771, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12673.rows), (8524, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12674.rows), (5097, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12675.rows), (5410, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12676.rows), (6549, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12677.rows), (6832, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12678.rows), (7761, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12679.rows), (7791, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12680.rows), (7988, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12681.rows), (10941, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12682.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12671.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12672.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12673.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12674.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12675.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12676.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12677.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12678.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12679.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12680.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12681.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12682.first_cover

end Group041

namespace Group042

def models : List (Nat × Rows) := [(12444, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12683.rows), (12513, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12684.rows), (12523, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12685.rows), (12567, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12686.rows), (12590, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12687.rows), (12597, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12688.rows), (7920, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12689.rows), (12457, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12690.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12683.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12684.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12685.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12686.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12687.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12688.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12689.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart12690.first_cover

end Group042

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models)))) ++ (((Group010.models ++ Group011.models) ++ (Group012.models ++ (Group013.models ++ Group014.models))) ++ ((Group015.models ++ (Group016.models ++ Group017.models)) ++ (Group018.models ++ (Group019.models ++ Group020.models))))) ++ ((((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models))) ++ ((Group026.models ++ (Group027.models ++ Group028.models)) ++ (Group029.models ++ (Group030.models ++ Group031.models)))) ++ (((Group032.models ++ Group033.models) ++ (Group034.models ++ (Group035.models ++ Group036.models))) ++ ((Group037.models ++ (Group038.models ++ Group039.models)) ++ (Group040.models ++ (Group041.models ++ Group042.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions (DispositionBank.append Group013.dispositions Group014.dispositions))) (DispositionBank.append (DispositionBank.append Group015.dispositions (DispositionBank.append Group016.dispositions Group017.dispositions)) (DispositionBank.append Group018.dispositions (DispositionBank.append Group019.dispositions Group020.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions))) (DispositionBank.append (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)) (DispositionBank.append Group029.dispositions (DispositionBank.append Group030.dispositions Group031.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group032.dispositions Group033.dispositions) (DispositionBank.append Group034.dispositions (DispositionBank.append Group035.dispositions Group036.dispositions))) (DispositionBank.append (DispositionBank.append Group037.dispositions (DispositionBank.append Group038.dispositions Group039.dispositions)) (DispositionBank.append Group040.dispositions (DispositionBank.append Group041.dispositions Group042.dispositions))))))

theorem count : models.length = 512 := rfl

#print axioms complete
#print axioms count
end RankedCover12179To12691

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
