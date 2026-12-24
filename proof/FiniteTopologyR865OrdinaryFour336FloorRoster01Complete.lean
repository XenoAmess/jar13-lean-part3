module

public import FiniteTopologyR865OrdinaryFour336RosterJoin
public import FiniteTopologySharpRise336Roster01
public import FiniteTopologyR865OrdinaryFour336Floor01Part0000
public import FiniteTopologyR865OrdinaryFour336Floor01Part0096
public import FiniteTopologyR865OrdinaryFour336Floor01Part0178
public import FiniteTopologyR865OrdinaryFour336Floor01Part0273
public import FiniteTopologyR865OrdinaryFour336Floor01Part0369
public import FiniteTopologyR865OrdinaryFour336Floor01Part0465
public import FiniteTopologyR865OrdinaryFour336Floor01Part0561
public import FiniteTopologyR865OrdinaryFour336Floor01Part0657
public import FiniteTopologyR865OrdinaryFour336Floor01Part0753
public import FiniteTopologyR865OrdinaryFour336Floor01Part0831
public import FiniteTopologyR865OrdinaryFour336Floor01Part0927
public import FiniteTopologyR865OrdinaryFour336Floor01Part1023
public import FiniteTopologyR865OrdinaryFour336Floor01Part1117
public import FiniteTopologyR865OrdinaryFour336Floor01Part1213
public import FiniteTopologyR865OrdinaryFour336Floor01Part1309
public import FiniteTopologyR865OrdinaryFour336Floor01Part1405
public import FiniteTopologyR865OrdinaryFour336Floor01Part1501
public import FiniteTopologyR865OrdinaryFour336Floor01Part1597
public import FiniteTopologyR865OrdinaryFour336Floor01Part1693
public import FiniteTopologyR865OrdinaryFour336Floor01Part1789
public import FiniteTopologyR865OrdinaryFour336Floor01Part1885
public import FiniteTopologyR865OrdinaryFour336Floor01Part1981
public import FiniteTopologyR865OrdinaryFour336Floor01Part2077
public import FiniteTopologyR865OrdinaryFour336Floor01Part2173
public import FiniteTopologyR865OrdinaryFour336Floor01Part2269
public import FiniteTopologyR865OrdinaryFour336Floor01Part2365
public import FiniteTopologyR865OrdinaryFour336Floor01Part2461
public import FiniteTopologyR865OrdinaryFour336Floor01Part2557

@[expose] public section

namespace FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Topology FiniteTopology.Shape336Light

universe u v

private theorem roster_size : roster01.toList.length = 2596 := by decide +kernel

def suffix027 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part2557.records.{u,v}

theorem suffix027_aligned : (suffix027.{u,v}).map (·.rows) = roster01.toList.drop 2557 := by
  unfold suffix027
  apply align_four_floor_final_slice
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part2557.aligned
  · rw [roster_size] <;> decide

def suffix026 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part2461.records.{u,v} ++ suffix027.{u,v}

theorem suffix026_aligned : (suffix026.{u,v}).map (·.rows) = roster01.toList.drop 2461 := by
  unfold suffix026
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part2461.aligned
  · exact suffix027_aligned

def suffix025 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part2365.records.{u,v} ++ suffix026.{u,v}

theorem suffix025_aligned : (suffix025.{u,v}).map (·.rows) = roster01.toList.drop 2365 := by
  unfold suffix025
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part2365.aligned
  · exact suffix026_aligned

def suffix024 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part2269.records.{u,v} ++ suffix025.{u,v}

theorem suffix024_aligned : (suffix024.{u,v}).map (·.rows) = roster01.toList.drop 2269 := by
  unfold suffix024
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part2269.aligned
  · exact suffix025_aligned

def suffix023 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part2173.records.{u,v} ++ suffix024.{u,v}

theorem suffix023_aligned : (suffix023.{u,v}).map (·.rows) = roster01.toList.drop 2173 := by
  unfold suffix023
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part2173.aligned
  · exact suffix024_aligned

def suffix022 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part2077.records.{u,v} ++ suffix023.{u,v}

theorem suffix022_aligned : (suffix022.{u,v}).map (·.rows) = roster01.toList.drop 2077 := by
  unfold suffix022
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part2077.aligned
  · exact suffix023_aligned

def suffix021 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part1981.records.{u,v} ++ suffix022.{u,v}

theorem suffix021_aligned : (suffix021.{u,v}).map (·.rows) = roster01.toList.drop 1981 := by
  unfold suffix021
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part1981.aligned
  · exact suffix022_aligned

def suffix020 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part1885.records.{u,v} ++ suffix021.{u,v}

theorem suffix020_aligned : (suffix020.{u,v}).map (·.rows) = roster01.toList.drop 1885 := by
  unfold suffix020
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part1885.aligned
  · exact suffix021_aligned

def suffix019 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part1789.records.{u,v} ++ suffix020.{u,v}

theorem suffix019_aligned : (suffix019.{u,v}).map (·.rows) = roster01.toList.drop 1789 := by
  unfold suffix019
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part1789.aligned
  · exact suffix020_aligned

def suffix018 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part1693.records.{u,v} ++ suffix019.{u,v}

theorem suffix018_aligned : (suffix018.{u,v}).map (·.rows) = roster01.toList.drop 1693 := by
  unfold suffix018
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part1693.aligned
  · exact suffix019_aligned

def suffix017 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part1597.records.{u,v} ++ suffix018.{u,v}

theorem suffix017_aligned : (suffix017.{u,v}).map (·.rows) = roster01.toList.drop 1597 := by
  unfold suffix017
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part1597.aligned
  · exact suffix018_aligned

def suffix016 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part1501.records.{u,v} ++ suffix017.{u,v}

theorem suffix016_aligned : (suffix016.{u,v}).map (·.rows) = roster01.toList.drop 1501 := by
  unfold suffix016
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part1501.aligned
  · exact suffix017_aligned

def suffix015 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part1405.records.{u,v} ++ suffix016.{u,v}

theorem suffix015_aligned : (suffix015.{u,v}).map (·.rows) = roster01.toList.drop 1405 := by
  unfold suffix015
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part1405.aligned
  · exact suffix016_aligned

def suffix014 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part1309.records.{u,v} ++ suffix015.{u,v}

theorem suffix014_aligned : (suffix014.{u,v}).map (·.rows) = roster01.toList.drop 1309 := by
  unfold suffix014
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part1309.aligned
  · exact suffix015_aligned

def suffix013 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part1213.records.{u,v} ++ suffix014.{u,v}

theorem suffix013_aligned : (suffix013.{u,v}).map (·.rows) = roster01.toList.drop 1213 := by
  unfold suffix013
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part1213.aligned
  · exact suffix014_aligned

def suffix012 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part1117.records.{u,v} ++ suffix013.{u,v}

theorem suffix012_aligned : (suffix012.{u,v}).map (·.rows) = roster01.toList.drop 1117 := by
  unfold suffix012
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part1117.aligned
  · exact suffix013_aligned

def suffix011 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part1023.records.{u,v} ++ suffix012.{u,v}

theorem suffix011_aligned : (suffix011.{u,v}).map (·.rows) = roster01.toList.drop 1023 := by
  unfold suffix011
  apply append_aligned_four_floor_slices (width := 94)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part1023.aligned
  · exact suffix012_aligned

def suffix010 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part0927.records.{u,v} ++ suffix011.{u,v}

theorem suffix010_aligned : (suffix010.{u,v}).map (·.rows) = roster01.toList.drop 927 := by
  unfold suffix010
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part0927.aligned
  · exact suffix011_aligned

def suffix009 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part0831.records.{u,v} ++ suffix010.{u,v}

theorem suffix009_aligned : (suffix009.{u,v}).map (·.rows) = roster01.toList.drop 831 := by
  unfold suffix009
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part0831.aligned
  · exact suffix010_aligned

def suffix008 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part0753.records.{u,v} ++ suffix009.{u,v}

theorem suffix008_aligned : (suffix008.{u,v}).map (·.rows) = roster01.toList.drop 753 := by
  unfold suffix008
  apply append_aligned_four_floor_slices (width := 78)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part0753.aligned
  · exact suffix009_aligned

def suffix007 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part0657.records.{u,v} ++ suffix008.{u,v}

theorem suffix007_aligned : (suffix007.{u,v}).map (·.rows) = roster01.toList.drop 657 := by
  unfold suffix007
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part0657.aligned
  · exact suffix008_aligned

def suffix006 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part0561.records.{u,v} ++ suffix007.{u,v}

theorem suffix006_aligned : (suffix006.{u,v}).map (·.rows) = roster01.toList.drop 561 := by
  unfold suffix006
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part0561.aligned
  · exact suffix007_aligned

def suffix005 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part0465.records.{u,v} ++ suffix006.{u,v}

theorem suffix005_aligned : (suffix005.{u,v}).map (·.rows) = roster01.toList.drop 465 := by
  unfold suffix005
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part0465.aligned
  · exact suffix006_aligned

def suffix004 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part0369.records.{u,v} ++ suffix005.{u,v}

theorem suffix004_aligned : (suffix004.{u,v}).map (·.rows) = roster01.toList.drop 369 := by
  unfold suffix004
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part0369.aligned
  · exact suffix005_aligned

def suffix003 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part0273.records.{u,v} ++ suffix004.{u,v}

theorem suffix003_aligned : (suffix003.{u,v}).map (·.rows) = roster01.toList.drop 273 := by
  unfold suffix003
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part0273.aligned
  · exact suffix004_aligned

def suffix002 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part0178.records.{u,v} ++ suffix003.{u,v}

theorem suffix002_aligned : (suffix002.{u,v}).map (·.rows) = roster01.toList.drop 178 := by
  unfold suffix002
  apply append_aligned_four_floor_slices (width := 95)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part0178.aligned
  · exact suffix003_aligned

def suffix001 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part0096.records.{u,v} ++ suffix002.{u,v}

theorem suffix001_aligned : (suffix001.{u,v}).map (·.rows) = roster01.toList.drop 96 := by
  unfold suffix001
  apply append_aligned_four_floor_slices (width := 82)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part0096.aligned
  · exact suffix002_aligned

def suffix000 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part0000.records.{u,v} ++ suffix001.{u,v}

theorem suffix000_aligned : (suffix000.{u,v}).map (·.rows) = roster01.toList.drop 0 := by
  unfold suffix000
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01Part0000.aligned
  · exact suffix001_aligned

theorem source_ge_three_of_roster01_row
    {r : Rows} (member : r ∈ roster01) (order : StrictOrder 12 r)
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {Q : Type v} [PartialOrder Q] (weak : IsWeakPoint x) (diagram : WeakDeletionOrderRetract x Q)
    (iso : CategoryOrder order ≃o Q) {a : Nat}
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet Q) 4) : 3 ≤ a := by
  have alignment : roster01.toList = (suffix000.{u,v}).map (·.rows) := by
    simpa only [List.drop_zero] using (suffix000_aligned.{u,v}).symm
  exact source_ge_three_of_aligned_four_floor_roster alignment
    (Array.mem_toList_iff.mpr member) order weak diagram iso before after

#print axioms source_ge_three_of_roster01_row

end FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster01
