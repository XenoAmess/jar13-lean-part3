module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10131To10143
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10143To10155
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10155To10167
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10167To10179
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10179To10191
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10191To10203
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10203To10215
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10215To10227
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10227To10239
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10239To10251
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10251To10263
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10263To10275
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10275To10287
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10287To10299
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10299To10311
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10311To10323
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10323To10335
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10335To10347
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10347To10359
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10359To10371
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10371To10383
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10383To10395
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10395To10407
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10407To10419
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10419To10431
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10431To10443
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10443To10455
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10455To10467
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10467To10479
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10479To10491
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10491To10503
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10503To10515
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10515To10527
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10527To10539
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10539To10551
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10551To10563
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10563To10575
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10575To10587
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10587To10599
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10599To10611
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10611To10623
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10623To10635
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt10635To10643

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover10131To10643

namespace Group000

def models : List (Nat × Rows) := [(360, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10131.rows), (1153, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10132.rows), (1331, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10133.rows), (1454, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10134.rows), (3496, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10135.rows), (3698, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10136.rows), (3717, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10137.rows), (4177, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10138.rows), (4410, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10139.rows), (4413, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10140.rows), (4437, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10141.rows), (4449, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10142.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10131.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10132.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10133.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10134.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10135.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10136.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10137.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10138.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10139.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10140.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10141.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10142.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(2207, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10143.rows), (2209, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10144.rows), (2365, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10145.rows), (11692, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10146.rows), (11797, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10147.rows), (11802, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10148.rows), (2448, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10149.rows), (2731, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10150.rows), (3186, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10151.rows), (3311, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10152.rows), (3398, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10153.rows), (4179, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10154.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10143.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10144.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10145.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10146.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10147.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10148.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10149.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10150.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10151.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10152.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10153.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10154.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(4188, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10155.rows), (4435, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10156.rows), (1022, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10157.rows), (4897, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10158.rows), (5062, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10159.rows), (5191, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10160.rows), (5217, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10161.rows), (5220, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10162.rows), (5221, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10163.rows), (5227, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10164.rows), (5269, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10165.rows), (5274, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10166.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10155.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10156.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10157.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10158.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10159.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10160.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10161.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10162.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10163.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10164.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10165.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10166.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(5359, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10167.rows), (5440, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10168.rows), (5451, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10169.rows), (5455, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10170.rows), (5459, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10171.rows), (5582, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10172.rows), (5595, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10173.rows), (5719, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10174.rows), (5723, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10175.rows), (5789, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10176.rows), (5819, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10177.rows), (5930, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10178.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10167.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10168.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10169.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10170.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10171.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10172.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10173.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10174.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10175.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10176.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10177.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10178.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(5931, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10179.rows), (6029, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10180.rows), (11586, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10181.rows), (11587, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10182.rows), (11665, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10183.rows), (11698, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10184.rows), (11711, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10185.rows), (11727, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10186.rows), (11769, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10187.rows), (11780, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10188.rows), (11784, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10189.rows), (11819, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10190.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10179.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10180.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10181.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10182.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10183.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10184.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10185.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10186.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10187.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10188.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10189.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10190.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(2395, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10191.rows), (4200, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10192.rows), (17206, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10193.rows), (4902, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10194.rows), (5059, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10195.rows), (5434, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10196.rows), (5446, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10197.rows), (5807, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10198.rows), (6879, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10199.rows), (11724, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10200.rows), (11732, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10201.rows), (11746, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10202.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10191.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10192.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10193.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10194.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10195.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10196.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10197.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10198.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10199.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10200.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10201.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10202.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(5727, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10203.rows), (6025, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10204.rows), (11545, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10205.rows), (16427, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10206.rows), (16432, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10207.rows), (17020, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10208.rows), (17028, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10209.rows), (17046, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10210.rows), (17773, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10211.rows), (18942, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10212.rows), (1135, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10213.rows), (559, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10214.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10203.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10204.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10205.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10206.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10207.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10208.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10209.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10210.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10211.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10212.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10213.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10214.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(1036, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10215.rows), (1041, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10216.rows), (1105, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10217.rows), (1073, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10218.rows), (1562, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10219.rows), (1572, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10220.rows), (9124, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10221.rows), (1197, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10222.rows), (728, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10223.rows), (981, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10224.rows), (3729, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10225.rows), (5797, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10226.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10215.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10216.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10217.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10218.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10219.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10220.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10221.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10222.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10223.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10224.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10225.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10226.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(1821, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10227.rows), (385, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10228.rows), (6164, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10229.rows), (6213, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10230.rows), (1887, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10231.rows), (1986, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10232.rows), (1989, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10233.rows), (2196, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10234.rows), (2211, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10235.rows), (32, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10236.rows), (216, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10237.rows), (3037, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10238.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10227.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10228.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10229.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10230.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10231.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10232.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10233.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10234.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10235.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10236.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10237.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10238.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(3499, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10239.rows), (3515, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10240.rows), (3697, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10241.rows), (3716, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10242.rows), (3905, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10243.rows), (3923, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10244.rows), (3968, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10245.rows), (3987, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10246.rows), (4076, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10247.rows), (4204, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10248.rows), (4290, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10249.rows), (4409, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10250.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10239.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10240.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10241.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10242.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10243.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10244.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10245.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10246.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10247.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10248.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10249.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10250.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(4524, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10251.rows), (4563, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10252.rows), (4569, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10253.rows), (4579, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10254.rows), (6301, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10255.rows), (17871, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10256.rows), (13528, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10257.rows), (1886, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10258.rows), (1917, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10259.rows), (2009, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10260.rows), (2146, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10261.rows), (2219, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10262.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10251.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10252.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10253.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10254.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10255.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10256.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10257.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10258.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10259.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10260.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10261.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10262.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(6246, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10263.rows), (6254, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10264.rows), (6270, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10265.rows), (9709, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10266.rows), (33, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10267.rows), (219, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10268.rows), (1769, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10269.rows), (1846, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10270.rows), (2908, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10271.rows), (3168, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10272.rows), (3952, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10273.rows), (3969, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10274.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10263.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10264.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10265.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10266.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10267.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10268.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10269.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10270.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10271.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10272.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10273.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10274.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(3996, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10275.rows), (4000, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10276.rows), (4095, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10277.rows), (4097, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10278.rows), (4176, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10279.rows), (4185, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10280.rows), (4440, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10281.rows), (4483, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10282.rows), (6296, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10283.rows), (17848, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10284.rows), (17874, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10285.rows), (17887, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10286.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10275.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10276.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10277.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10278.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10279.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10280.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10281.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10282.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10283.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10284.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10285.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10286.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(17894, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10287.rows), (17897, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10288.rows), (369, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10289.rows), (5702, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10290.rows), (5849, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10291.rows), (5867, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10292.rows), (5889, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10293.rows), (5892, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10294.rows), (5990, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10295.rows), (5991, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10296.rows), (6022, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10297.rows), (11184, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10298.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10287.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10288.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10289.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10290.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10291.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10292.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10293.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10294.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10295.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10296.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10297.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10298.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(11342, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10299.rows), (11466, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10300.rows), (11494, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10301.rows), (13319, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10302.rows), (1843, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10303.rows), (1861, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10304.rows), (2469, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10305.rows), (3408, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10306.rows), (3412, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10307.rows), (3416, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10308.rows), (4480, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10309.rows), (4517, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10310.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10299.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10300.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10301.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10302.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10303.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10304.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10305.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10306.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10307.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10308.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10309.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10310.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(4520, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10311.rows), (4582, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10312.rows), (18095, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10313.rows), (4822, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10314.rows), (5281, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10315.rows), (5377, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10316.rows), (5682, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10317.rows), (5689, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10318.rows), (6018, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10319.rows), (6053, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10320.rows), (6065, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10321.rows), (6076, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10322.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10311.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10312.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10313.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10314.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10315.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10316.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10317.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10318.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10319.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10320.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10321.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10322.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(6563, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10323.rows), (7866, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10324.rows), (7911, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10325.rows), (10952, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10326.rows), (11474, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10327.rows), (12119, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10328.rows), (12146, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10329.rows), (12290, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10330.rows), (2419, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10331.rows), (3047, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10332.rows), (3406, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10333.rows), (3417, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10334.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10323.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10324.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10325.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10326.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10327.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10328.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10329.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10330.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10331.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10332.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10333.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10334.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(5530, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10335.rows), (5693, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10336.rows), (6060, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10337.rows), (6066, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10338.rows), (6349, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10339.rows), (8197, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10340.rows), (11935, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10341.rows), (12671, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10342.rows), (17920, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10343.rows), (8880, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10344.rows), (14504, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10345.rows), (7718, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10346.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10335.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10336.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10337.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10338.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10339.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10340.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10341.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10342.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10343.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10344.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10345.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10346.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(11499, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10347.rows), (14804, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10348.rows), (14860, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10349.rows), (1815, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10350.rows), (7819, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10351.rows), (7823, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10352.rows), (12304, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10353.rows), (7753, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10354.rows), (3718, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10355.rows), (5602, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10356.rows), (12198, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10357.rows), (12201, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10358.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10347.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10348.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10349.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10350.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10351.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10352.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10353.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10354.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10355.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10356.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10357.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10358.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(12328, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10359.rows), (12384, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10360.rows), (12426, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10361.rows), (12455, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10362.rows), (12504, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10363.rows), (12509, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10364.rows), (12511, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10365.rows), (12549, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10366.rows), (12552, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10367.rows), (12581, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10368.rows), (12583, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10369.rows), (11621, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10370.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10359.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10360.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10361.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10362.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10363.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10364.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10365.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10366.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10367.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10368.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10369.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10370.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(12228, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10371.rows), (12243, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10372.rows), (12256, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10373.rows), (12333, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10374.rows), (12335, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10375.rows), (12387, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10376.rows), (12428, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10377.rows), (12623, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10378.rows), (12625, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10379.rows), (10043, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10380.rows), (2084, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10381.rows), (3699, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10382.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10371.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10372.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10373.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10374.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10375.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10376.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10377.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10378.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10379.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10380.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10381.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10382.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(3919, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10383.rows), (2110, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10384.rows), (2192, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10385.rows), (2274, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10386.rows), (4432, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10387.rows), (4446, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10388.rows), (2236, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10389.rows), (2344, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10390.rows), (2357, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10391.rows), (246, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10392.rows), (2410, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10393.rows), (2451, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10394.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10383.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10384.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10385.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10386.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10387.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10388.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10389.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10390.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10391.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10392.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10393.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10394.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(2455, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10395.rows), (2467, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10396.rows), (3173, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10397.rows), (4427, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10398.rows), (4444, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10399.rows), (4917, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10400.rows), (5136, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10401.rows), (5008, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10402.rows), (537, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10403.rows), (576, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10404.rows), (920, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10405.rows), (1151, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10406.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10395.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10396.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10397.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10398.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10399.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10400.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10401.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10402.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10403.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10404.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10405.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10406.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(1549, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10407.rows), (1716, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10408.rows), (328, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10409.rows), (396, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10410.rows), (1565, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10411.rows), (1640, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10412.rows), (1660, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10413.rows), (1719, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10414.rows), (308, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10415.rows), (4914, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10416.rows), (5270, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10417.rows), (11740, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10418.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10407.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10408.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10409.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10410.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10411.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10412.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10413.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10414.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10415.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10416.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10417.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10418.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(12296, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10419.rows), (909, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10420.rows), (2668, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10421.rows), (11703, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10422.rows), (11838, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10423.rows), (17879, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10424.rows), (7420, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10425.rows), (7707, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10426.rows), (11753, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10427.rows), (11850, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10428.rows), (6276, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10429.rows), (15209, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10430.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10419.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10420.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10421.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10422.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10423.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10424.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10425.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10426.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10427.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10428.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10429.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10430.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(15485, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10431.rows), (3321, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10432.rows), (3973, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10433.rows), (3994, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10434.rows), (5981, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10435.rows), (11670, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10436.rows), (4250, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10437.rows), (1955, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10438.rows), (2169, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10439.rows), (2176, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10440.rows), (2179, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10441.rows), (2214, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10442.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10431.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10432.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10433.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10434.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10435.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10436.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10437.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10438.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10439.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10440.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10441.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10442.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(2227, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10443.rows), (1972, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10444.rows), (2203, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10445.rows), (2432, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10446.rows), (2456, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10447.rows), (2444, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10448.rows), (15989, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10449.rows), (229, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10450.rows), (2338, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10451.rows), (1445, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10452.rows), (4075, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10453.rows), (2123, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10454.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10443.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10444.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10445.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10446.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10447.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10448.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10449.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10450.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10451.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10452.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10453.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10454.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(2376, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10455.rows), (6268, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10456.rows), (2428, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10457.rows), (2446, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10458.rows), (3955, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10459.rows), (4482, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10460.rows), (4501, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10461.rows), (8746, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10462.rows), (2439, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10463.rows), (4251, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10464.rows), (7830, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10465.rows), (7832, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10466.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10455.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10456.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10457.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10458.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10459.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10460.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10461.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10462.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10463.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10464.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10465.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10466.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(7952, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10467.rows), (2060, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10468.rows), (257, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10469.rows), (2472, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10470.rows), (10066, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10471.rows), (15176, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10472.rows), (16259, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10473.rows), (16424, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10474.rows), (16868, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10475.rows), (3728, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10476.rows), (1500, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10477.rows), (4193, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10478.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10467.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10468.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10469.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10470.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10471.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10472.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10473.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10474.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10475.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10476.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10477.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10478.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(12602, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10479.rows), (6044, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10480.rows), (12638, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10481.rows), (2050, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10482.rows), (2100, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10483.rows), (103, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10484.rows), (6217, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10485.rows), (6221, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10486.rows), (2090, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10487.rows), (2191, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10488.rows), (2243, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10489.rows), (2245, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10490.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10479.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10480.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10481.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10482.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10483.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10484.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10485.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10486.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10487.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10488.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10489.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10490.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(2265, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10491.rows), (2317, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10492.rows), (2324, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10493.rows), (2333, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10494.rows), (2366, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10495.rows), (35, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10496.rows), (240, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10497.rows), (247, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10498.rows), (374, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10499.rows), (4566, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10500.rows), (2148, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10501.rows), (2262, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10502.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10491.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10492.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10493.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10494.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10495.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10496.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10497.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10498.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10499.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10500.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10501.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10502.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(2303, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10503.rows), (9782, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10504.rows), (6232, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10505.rows), (6263, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10506.rows), (2458, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10507.rows), (4580, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10508.rows), (4610, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10509.rows), (110, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10510.rows), (4807, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10511.rows), (4811, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10512.rows), (5004, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10513.rows), (5017, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10514.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10503.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10504.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10505.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10506.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10507.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10508.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10509.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10510.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10511.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10512.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10513.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10514.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(5044, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10515.rows), (5063, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10516.rows), (5208, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10517.rows), (5222, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10518.rows), (5358, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10519.rows), (5566, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10520.rows), (5573, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10521.rows), (5605, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10522.rows), (5895, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10523.rows), (5906, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10524.rows), (6028, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10525.rows), (7384, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10526.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10515.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10516.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10517.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10518.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10519.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10520.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10521.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10522.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10523.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10524.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10525.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10526.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(7456, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10527.rows), (13819, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10528.rows), (13844, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10529.rows), (5323, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10530.rows), (5328, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10531.rows), (5707, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10532.rows), (5716, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10533.rows), (5776, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10534.rows), (6311, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10535.rows), (7622, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10536.rows), (7649, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10537.rows), (13789, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10538.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10527.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10528.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10529.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10530.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10531.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10532.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10533.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10534.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10535.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10536.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10537.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10538.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(13870, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10539.rows), (13929, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10540.rows), (13979, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10541.rows), (14014, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10542.rows), (14019, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10543.rows), (13934, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10544.rows), (1165, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10545.rows), (1221, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10546.rows), (600, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10547.rows), (821, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10548.rows), (919, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10549.rows), (1415, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10550.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10539.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10540.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10541.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10542.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10543.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10544.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10545.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10546.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10547.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10548.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10549.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10550.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(4270, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10551.rows), (1430, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10552.rows), (1568, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10553.rows), (5018, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10554.rows), (5072, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10555.rows), (5223, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10556.rows), (5477, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10557.rows), (5910, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10558.rows), (6014, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10559.rows), (11770, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10560.rows), (11835, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10561.rows), (11837, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10562.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10551.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10552.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10553.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10554.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10555.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10556.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10557.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10558.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10559.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10560.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10561.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10562.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(11620, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10563.rows), (6223, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10564.rows), (2272, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10565.rows), (2825, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10566.rows), (2917, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10567.rows), (4412, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10568.rows), (6182, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10569.rows), (6247, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10570.rows), (6271, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10571.rows), (6275, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10572.rows), (6278, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10573.rows), (11661, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10574.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10563.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10564.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10565.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10566.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10567.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10568.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10569.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10570.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10571.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10572.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10573.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10574.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(11694, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10575.rows), (17970, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10576.rows), (2717, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10577.rows), (17895, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10578.rows), (4763, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10579.rows), (4820, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10580.rows), (4978, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10581.rows), (5175, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10582.rows), (5233, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10583.rows), (5235, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10584.rows), (5313, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10585.rows), (5699, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10586.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10575.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10576.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10577.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10578.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10579.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10580.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10581.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10582.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10583.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10584.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10585.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10586.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(5730, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10587.rows), (5821, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10588.rows), (5824, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10589.rows), (5825, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10590.rows), (5826, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10591.rows), (5883, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10592.rows), (5936, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10593.rows), (5987, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10594.rows), (7197, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10595.rows), (7369, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10596.rows), (8733, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10597.rows), (8738, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10598.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10587.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10588.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10589.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10590.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10591.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10592.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10593.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10594.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10595.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10596.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10597.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10598.first_cover

end Group038

namespace Group039

def models : List (Nat × Rows) := [(8739, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10599.rows), (10700, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10600.rows), (11535, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10601.rows), (11542, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10602.rows), (11701, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10603.rows), (11785, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10604.rows), (12853, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10605.rows), (14041, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10606.rows), (17990, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10607.rows), (3041, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10608.rows), (4644, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10609.rows), (4783, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10610.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10599.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10600.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10601.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10602.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10603.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10604.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10605.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10606.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10607.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10608.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10609.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10610.first_cover

end Group039

namespace Group040

def models : List (Nat × Rows) := [(4796, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10611.rows), (4840, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10612.rows), (5073, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10613.rows), (5384, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10614.rows), (5462, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10615.rows), (5679, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10616.rows), (5718, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10617.rows), (6887, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10618.rows), (6898, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10619.rows), (7623, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10620.rows), (7638, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10621.rows), (7787, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10622.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10611.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10612.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10613.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10614.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10615.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10616.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10617.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10618.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10619.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10620.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10621.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10622.first_cover

end Group040

namespace Group041

def models : List (Nat × Rows) := [(7789, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10623.rows), (7925, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10624.rows), (11540, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10625.rows), (11752, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10626.rows), (12478, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10627.rows), (12539, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10628.rows), (5314, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10629.rows), (5691, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10630.rows), (5754, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10631.rows), (6061, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10632.rows), (11590, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10633.rows), (12226, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10634.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10623.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10624.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10625.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10626.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10627.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10628.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10629.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10630.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10631.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10632.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10633.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10634.first_cover

end Group041

namespace Group042

def models : List (Nat × Rows) := [(12955, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10635.rows), (10813, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10636.rows), (18894, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10637.rows), (4191, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10638.rows), (5331, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10639.rows), (5799, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10640.rows), (3513, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10641.rows), (4180, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10642.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10635.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10636.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10637.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10638.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10639.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10640.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10641.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart10642.first_cover

end Group042

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models)))) ++ (((Group010.models ++ Group011.models) ++ (Group012.models ++ (Group013.models ++ Group014.models))) ++ ((Group015.models ++ (Group016.models ++ Group017.models)) ++ (Group018.models ++ (Group019.models ++ Group020.models))))) ++ ((((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models))) ++ ((Group026.models ++ (Group027.models ++ Group028.models)) ++ (Group029.models ++ (Group030.models ++ Group031.models)))) ++ (((Group032.models ++ Group033.models) ++ (Group034.models ++ (Group035.models ++ Group036.models))) ++ ((Group037.models ++ (Group038.models ++ Group039.models)) ++ (Group040.models ++ (Group041.models ++ Group042.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions (DispositionBank.append Group013.dispositions Group014.dispositions))) (DispositionBank.append (DispositionBank.append Group015.dispositions (DispositionBank.append Group016.dispositions Group017.dispositions)) (DispositionBank.append Group018.dispositions (DispositionBank.append Group019.dispositions Group020.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions))) (DispositionBank.append (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)) (DispositionBank.append Group029.dispositions (DispositionBank.append Group030.dispositions Group031.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group032.dispositions Group033.dispositions) (DispositionBank.append Group034.dispositions (DispositionBank.append Group035.dispositions Group036.dispositions))) (DispositionBank.append (DispositionBank.append Group037.dispositions (DispositionBank.append Group038.dispositions Group039.dispositions)) (DispositionBank.append Group040.dispositions (DispositionBank.append Group041.dispositions Group042.dispositions))))))

theorem count : models.length = 512 := rfl

#print axioms complete
#print axioms count
end RankedCover10131To10643

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
