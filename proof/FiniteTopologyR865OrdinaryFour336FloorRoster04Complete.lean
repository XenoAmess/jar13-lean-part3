module

public import FiniteTopologyR865OrdinaryFour336RosterJoin
public import FiniteTopologySharpRise336Roster04
public import FiniteTopologyR865OrdinaryFour336Floor04Part0000
public import FiniteTopologyR865OrdinaryFour336Floor04Part0096
public import FiniteTopologyR865OrdinaryFour336Floor04Part0192
public import FiniteTopologyR865OrdinaryFour336Floor04Part0254
public import FiniteTopologyR865OrdinaryFour336Floor04Part0333
public import FiniteTopologyR865OrdinaryFour336Floor04Part0381
public import FiniteTopologyR865OrdinaryFour336Floor04Part0477
public import FiniteTopologyR865OrdinaryFour336Floor04Part0573
public import FiniteTopologyR865OrdinaryFour336Floor04Part0669
public import FiniteTopologyR865OrdinaryFour336Floor04Part0739
public import FiniteTopologyR865OrdinaryFour336Floor04Part0810
public import FiniteTopologyR865OrdinaryFour336Floor04Part0902
public import FiniteTopologyR865OrdinaryFour336Floor04Part0998
public import FiniteTopologyR865OrdinaryFour336Floor04Part1078
public import FiniteTopologyR865OrdinaryFour336Floor04Part1170
public import FiniteTopologyR865OrdinaryFour336Floor04Part1240
public import FiniteTopologyR865OrdinaryFour336Floor04Part1311
public import FiniteTopologyR865OrdinaryFour336Floor04Part1383
public import FiniteTopologyR865OrdinaryFour336Floor04Part1479
public import FiniteTopologyR865OrdinaryFour336Floor04Part1575
public import FiniteTopologyR865OrdinaryFour336Floor04Part1671
public import FiniteTopologyR865OrdinaryFour336Floor04Part1757
public import FiniteTopologyR865OrdinaryFour336Floor04Part1836
public import FiniteTopologyR865OrdinaryFour336Floor04Part1914
public import FiniteTopologyR865OrdinaryFour336Floor04Part2010
public import FiniteTopologyR865OrdinaryFour336Floor04Part2106
public import FiniteTopologyR865OrdinaryFour336Floor04Part2202
public import FiniteTopologyR865OrdinaryFour336Floor04Part2288
public import FiniteTopologyR865OrdinaryFour336Floor04Part2353
public import FiniteTopologyR865OrdinaryFour336Floor04Part2411
public import FiniteTopologyR865OrdinaryFour336Floor04Part2507
public import FiniteTopologyR865OrdinaryFour336Floor04Part2603
public import FiniteTopologyR865OrdinaryFour336Floor04Part2699
public import FiniteTopologyR865OrdinaryFour336Floor04Part2795
public import FiniteTopologyR865OrdinaryFour336Floor04Part2885
public import FiniteTopologyR865OrdinaryFour336Floor04Part2979
public import FiniteTopologyR865OrdinaryFour336Floor04Part3041
public import FiniteTopologyR865OrdinaryFour336Floor04Part3136
public import FiniteTopologyR865OrdinaryFour336Floor04Part3208
public import FiniteTopologyR865OrdinaryFour336Floor04Part3286
public import FiniteTopologyR865OrdinaryFour336Floor04Part3351
public import FiniteTopologyR865OrdinaryFour336Floor04Part3412
public import FiniteTopologyR865OrdinaryFour336Floor04Part3494
public import FiniteTopologyR865OrdinaryFour336Floor04Part3590
public import FiniteTopologyR865OrdinaryFour336Floor04Part3662
public import FiniteTopologyR865OrdinaryFour336Floor04Part3717
public import FiniteTopologyR865OrdinaryFour336Floor04Part3813

@[expose] public section

namespace FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Topology FiniteTopology.Shape336Light

universe u v

private theorem roster_size : roster04.toList.length = 3881 := by decide +kernel

def suffix046 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part3813.records.{u,v}

theorem suffix046_aligned : (suffix046.{u,v}).map (·.rows) = roster04.toList.drop 3813 := by
  unfold suffix046
  apply align_four_floor_final_slice
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part3813.aligned
  · rw [roster_size] <;> decide

def suffix045 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part3717.records.{u,v} ++ suffix046.{u,v}

theorem suffix045_aligned : (suffix045.{u,v}).map (·.rows) = roster04.toList.drop 3717 := by
  unfold suffix045
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part3717.aligned
  · exact suffix046_aligned

def suffix044 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part3662.records.{u,v} ++ suffix045.{u,v}

theorem suffix044_aligned : (suffix044.{u,v}).map (·.rows) = roster04.toList.drop 3662 := by
  unfold suffix044
  apply append_aligned_four_floor_slices (width := 55)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part3662.aligned
  · exact suffix045_aligned

def suffix043 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part3590.records.{u,v} ++ suffix044.{u,v}

theorem suffix043_aligned : (suffix043.{u,v}).map (·.rows) = roster04.toList.drop 3590 := by
  unfold suffix043
  apply append_aligned_four_floor_slices (width := 72)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part3590.aligned
  · exact suffix044_aligned

def suffix042 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part3494.records.{u,v} ++ suffix043.{u,v}

theorem suffix042_aligned : (suffix042.{u,v}).map (·.rows) = roster04.toList.drop 3494 := by
  unfold suffix042
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part3494.aligned
  · exact suffix043_aligned

def suffix041 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part3412.records.{u,v} ++ suffix042.{u,v}

theorem suffix041_aligned : (suffix041.{u,v}).map (·.rows) = roster04.toList.drop 3412 := by
  unfold suffix041
  apply append_aligned_four_floor_slices (width := 82)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part3412.aligned
  · exact suffix042_aligned

def suffix040 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part3351.records.{u,v} ++ suffix041.{u,v}

theorem suffix040_aligned : (suffix040.{u,v}).map (·.rows) = roster04.toList.drop 3351 := by
  unfold suffix040
  apply append_aligned_four_floor_slices (width := 61)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part3351.aligned
  · exact suffix041_aligned

def suffix039 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part3286.records.{u,v} ++ suffix040.{u,v}

theorem suffix039_aligned : (suffix039.{u,v}).map (·.rows) = roster04.toList.drop 3286 := by
  unfold suffix039
  apply append_aligned_four_floor_slices (width := 65)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part3286.aligned
  · exact suffix040_aligned

def suffix038 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part3208.records.{u,v} ++ suffix039.{u,v}

theorem suffix038_aligned : (suffix038.{u,v}).map (·.rows) = roster04.toList.drop 3208 := by
  unfold suffix038
  apply append_aligned_four_floor_slices (width := 78)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part3208.aligned
  · exact suffix039_aligned

def suffix037 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part3136.records.{u,v} ++ suffix038.{u,v}

theorem suffix037_aligned : (suffix037.{u,v}).map (·.rows) = roster04.toList.drop 3136 := by
  unfold suffix037
  apply append_aligned_four_floor_slices (width := 72)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part3136.aligned
  · exact suffix038_aligned

def suffix036 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part3041.records.{u,v} ++ suffix037.{u,v}

theorem suffix036_aligned : (suffix036.{u,v}).map (·.rows) = roster04.toList.drop 3041 := by
  unfold suffix036
  apply append_aligned_four_floor_slices (width := 95)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part3041.aligned
  · exact suffix037_aligned

def suffix035 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part2979.records.{u,v} ++ suffix036.{u,v}

theorem suffix035_aligned : (suffix035.{u,v}).map (·.rows) = roster04.toList.drop 2979 := by
  unfold suffix035
  apply append_aligned_four_floor_slices (width := 62)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part2979.aligned
  · exact suffix036_aligned

def suffix034 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part2885.records.{u,v} ++ suffix035.{u,v}

theorem suffix034_aligned : (suffix034.{u,v}).map (·.rows) = roster04.toList.drop 2885 := by
  unfold suffix034
  apply append_aligned_four_floor_slices (width := 94)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part2885.aligned
  · exact suffix035_aligned

def suffix033 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part2795.records.{u,v} ++ suffix034.{u,v}

theorem suffix033_aligned : (suffix033.{u,v}).map (·.rows) = roster04.toList.drop 2795 := by
  unfold suffix033
  apply append_aligned_four_floor_slices (width := 90)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part2795.aligned
  · exact suffix034_aligned

def suffix032 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part2699.records.{u,v} ++ suffix033.{u,v}

theorem suffix032_aligned : (suffix032.{u,v}).map (·.rows) = roster04.toList.drop 2699 := by
  unfold suffix032
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part2699.aligned
  · exact suffix033_aligned

def suffix031 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part2603.records.{u,v} ++ suffix032.{u,v}

theorem suffix031_aligned : (suffix031.{u,v}).map (·.rows) = roster04.toList.drop 2603 := by
  unfold suffix031
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part2603.aligned
  · exact suffix032_aligned

def suffix030 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part2507.records.{u,v} ++ suffix031.{u,v}

theorem suffix030_aligned : (suffix030.{u,v}).map (·.rows) = roster04.toList.drop 2507 := by
  unfold suffix030
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part2507.aligned
  · exact suffix031_aligned

def suffix029 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part2411.records.{u,v} ++ suffix030.{u,v}

theorem suffix029_aligned : (suffix029.{u,v}).map (·.rows) = roster04.toList.drop 2411 := by
  unfold suffix029
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part2411.aligned
  · exact suffix030_aligned

def suffix028 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part2353.records.{u,v} ++ suffix029.{u,v}

theorem suffix028_aligned : (suffix028.{u,v}).map (·.rows) = roster04.toList.drop 2353 := by
  unfold suffix028
  apply append_aligned_four_floor_slices (width := 58)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part2353.aligned
  · exact suffix029_aligned

def suffix027 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part2288.records.{u,v} ++ suffix028.{u,v}

theorem suffix027_aligned : (suffix027.{u,v}).map (·.rows) = roster04.toList.drop 2288 := by
  unfold suffix027
  apply append_aligned_four_floor_slices (width := 65)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part2288.aligned
  · exact suffix028_aligned

def suffix026 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part2202.records.{u,v} ++ suffix027.{u,v}

theorem suffix026_aligned : (suffix026.{u,v}).map (·.rows) = roster04.toList.drop 2202 := by
  unfold suffix026
  apply append_aligned_four_floor_slices (width := 86)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part2202.aligned
  · exact suffix027_aligned

def suffix025 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part2106.records.{u,v} ++ suffix026.{u,v}

theorem suffix025_aligned : (suffix025.{u,v}).map (·.rows) = roster04.toList.drop 2106 := by
  unfold suffix025
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part2106.aligned
  · exact suffix026_aligned

def suffix024 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part2010.records.{u,v} ++ suffix025.{u,v}

theorem suffix024_aligned : (suffix024.{u,v}).map (·.rows) = roster04.toList.drop 2010 := by
  unfold suffix024
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part2010.aligned
  · exact suffix025_aligned

def suffix023 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part1914.records.{u,v} ++ suffix024.{u,v}

theorem suffix023_aligned : (suffix023.{u,v}).map (·.rows) = roster04.toList.drop 1914 := by
  unfold suffix023
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part1914.aligned
  · exact suffix024_aligned

def suffix022 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part1836.records.{u,v} ++ suffix023.{u,v}

theorem suffix022_aligned : (suffix022.{u,v}).map (·.rows) = roster04.toList.drop 1836 := by
  unfold suffix022
  apply append_aligned_four_floor_slices (width := 78)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part1836.aligned
  · exact suffix023_aligned

def suffix021 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part1757.records.{u,v} ++ suffix022.{u,v}

theorem suffix021_aligned : (suffix021.{u,v}).map (·.rows) = roster04.toList.drop 1757 := by
  unfold suffix021
  apply append_aligned_four_floor_slices (width := 79)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part1757.aligned
  · exact suffix022_aligned

def suffix020 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part1671.records.{u,v} ++ suffix021.{u,v}

theorem suffix020_aligned : (suffix020.{u,v}).map (·.rows) = roster04.toList.drop 1671 := by
  unfold suffix020
  apply append_aligned_four_floor_slices (width := 86)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part1671.aligned
  · exact suffix021_aligned

def suffix019 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part1575.records.{u,v} ++ suffix020.{u,v}

theorem suffix019_aligned : (suffix019.{u,v}).map (·.rows) = roster04.toList.drop 1575 := by
  unfold suffix019
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part1575.aligned
  · exact suffix020_aligned

def suffix018 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part1479.records.{u,v} ++ suffix019.{u,v}

theorem suffix018_aligned : (suffix018.{u,v}).map (·.rows) = roster04.toList.drop 1479 := by
  unfold suffix018
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part1479.aligned
  · exact suffix019_aligned

def suffix017 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part1383.records.{u,v} ++ suffix018.{u,v}

theorem suffix017_aligned : (suffix017.{u,v}).map (·.rows) = roster04.toList.drop 1383 := by
  unfold suffix017
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part1383.aligned
  · exact suffix018_aligned

def suffix016 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part1311.records.{u,v} ++ suffix017.{u,v}

theorem suffix016_aligned : (suffix016.{u,v}).map (·.rows) = roster04.toList.drop 1311 := by
  unfold suffix016
  apply append_aligned_four_floor_slices (width := 72)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part1311.aligned
  · exact suffix017_aligned

def suffix015 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part1240.records.{u,v} ++ suffix016.{u,v}

theorem suffix015_aligned : (suffix015.{u,v}).map (·.rows) = roster04.toList.drop 1240 := by
  unfold suffix015
  apply append_aligned_four_floor_slices (width := 71)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part1240.aligned
  · exact suffix016_aligned

def suffix014 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part1170.records.{u,v} ++ suffix015.{u,v}

theorem suffix014_aligned : (suffix014.{u,v}).map (·.rows) = roster04.toList.drop 1170 := by
  unfold suffix014
  apply append_aligned_four_floor_slices (width := 70)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part1170.aligned
  · exact suffix015_aligned

def suffix013 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part1078.records.{u,v} ++ suffix014.{u,v}

theorem suffix013_aligned : (suffix013.{u,v}).map (·.rows) = roster04.toList.drop 1078 := by
  unfold suffix013
  apply append_aligned_four_floor_slices (width := 92)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part1078.aligned
  · exact suffix014_aligned

def suffix012 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0998.records.{u,v} ++ suffix013.{u,v}

theorem suffix012_aligned : (suffix012.{u,v}).map (·.rows) = roster04.toList.drop 998 := by
  unfold suffix012
  apply append_aligned_four_floor_slices (width := 80)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0998.aligned
  · exact suffix013_aligned

def suffix011 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0902.records.{u,v} ++ suffix012.{u,v}

theorem suffix011_aligned : (suffix011.{u,v}).map (·.rows) = roster04.toList.drop 902 := by
  unfold suffix011
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0902.aligned
  · exact suffix012_aligned

def suffix010 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0810.records.{u,v} ++ suffix011.{u,v}

theorem suffix010_aligned : (suffix010.{u,v}).map (·.rows) = roster04.toList.drop 810 := by
  unfold suffix010
  apply append_aligned_four_floor_slices (width := 92)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0810.aligned
  · exact suffix011_aligned

def suffix009 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0739.records.{u,v} ++ suffix010.{u,v}

theorem suffix009_aligned : (suffix009.{u,v}).map (·.rows) = roster04.toList.drop 739 := by
  unfold suffix009
  apply append_aligned_four_floor_slices (width := 71)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0739.aligned
  · exact suffix010_aligned

def suffix008 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0669.records.{u,v} ++ suffix009.{u,v}

theorem suffix008_aligned : (suffix008.{u,v}).map (·.rows) = roster04.toList.drop 669 := by
  unfold suffix008
  apply append_aligned_four_floor_slices (width := 70)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0669.aligned
  · exact suffix009_aligned

def suffix007 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0573.records.{u,v} ++ suffix008.{u,v}

theorem suffix007_aligned : (suffix007.{u,v}).map (·.rows) = roster04.toList.drop 573 := by
  unfold suffix007
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0573.aligned
  · exact suffix008_aligned

def suffix006 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0477.records.{u,v} ++ suffix007.{u,v}

theorem suffix006_aligned : (suffix006.{u,v}).map (·.rows) = roster04.toList.drop 477 := by
  unfold suffix006
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0477.aligned
  · exact suffix007_aligned

def suffix005 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0381.records.{u,v} ++ suffix006.{u,v}

theorem suffix005_aligned : (suffix005.{u,v}).map (·.rows) = roster04.toList.drop 381 := by
  unfold suffix005
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0381.aligned
  · exact suffix006_aligned

def suffix004 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0333.records.{u,v} ++ suffix005.{u,v}

theorem suffix004_aligned : (suffix004.{u,v}).map (·.rows) = roster04.toList.drop 333 := by
  unfold suffix004
  apply append_aligned_four_floor_slices (width := 48)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0333.aligned
  · exact suffix005_aligned

def suffix003 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0254.records.{u,v} ++ suffix004.{u,v}

theorem suffix003_aligned : (suffix003.{u,v}).map (·.rows) = roster04.toList.drop 254 := by
  unfold suffix003
  apply append_aligned_four_floor_slices (width := 79)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0254.aligned
  · exact suffix004_aligned

def suffix002 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0192.records.{u,v} ++ suffix003.{u,v}

theorem suffix002_aligned : (suffix002.{u,v}).map (·.rows) = roster04.toList.drop 192 := by
  unfold suffix002
  apply append_aligned_four_floor_slices (width := 62)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0192.aligned
  · exact suffix003_aligned

def suffix001 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0096.records.{u,v} ++ suffix002.{u,v}

theorem suffix001_aligned : (suffix001.{u,v}).map (·.rows) = roster04.toList.drop 96 := by
  unfold suffix001
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0096.aligned
  · exact suffix002_aligned

def suffix000 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0000.records.{u,v} ++ suffix001.{u,v}

theorem suffix000_aligned : (suffix000.{u,v}).map (·.rows) = roster04.toList.drop 0 := by
  unfold suffix000
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04Part0000.aligned
  · exact suffix001_aligned

theorem source_ge_three_of_roster04_row
    {r : Rows} (member : r ∈ roster04) (order : StrictOrder 12 r)
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {Q : Type v} [PartialOrder Q] (weak : IsWeakPoint x) (diagram : WeakDeletionOrderRetract x Q)
    (iso : CategoryOrder order ≃o Q) {a : Nat}
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet Q) 4) : 3 ≤ a := by
  have alignment : roster04.toList = (suffix000.{u,v}).map (·.rows) := by
    simpa only [List.drop_zero] using (suffix000_aligned.{u,v}).symm
  exact source_ge_three_of_aligned_four_floor_roster alignment
    (Array.mem_toList_iff.mpr member) order weak diagram iso before after

#print axioms source_ge_three_of_roster04_row

end FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster04
