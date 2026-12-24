module

public import FiniteTopologyR865OrdinaryFour336RosterJoin
public import FiniteTopologySharpRise336Roster05
public import FiniteTopologyR865OrdinaryFour336Floor05Part0000
public import FiniteTopologyR865OrdinaryFour336Floor05Part0096
public import FiniteTopologyR865OrdinaryFour336Floor05Part0192
public import FiniteTopologyR865OrdinaryFour336Floor05Part0288
public import FiniteTopologyR865OrdinaryFour336Floor05Part0384
public import FiniteTopologyR865OrdinaryFour336Floor05Part0480
public import FiniteTopologyR865OrdinaryFour336Floor05Part0576
public import FiniteTopologyR865OrdinaryFour336Floor05Part0672
public import FiniteTopologyR865OrdinaryFour336Floor05Part0768
public import FiniteTopologyR865OrdinaryFour336Floor05Part0864
public import FiniteTopologyR865OrdinaryFour336Floor05Part0960
public import FiniteTopologyR865OrdinaryFour336Floor05Part1056
public import FiniteTopologyR865OrdinaryFour336Floor05Part1152

@[expose] public section

namespace FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Topology FiniteTopology.Shape336Light

universe u v

private theorem roster_size : roster05.toList.length = 1190 := by decide +kernel

def suffix012 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part1152.records.{u,v}

theorem suffix012_aligned : (suffix012.{u,v}).map (·.rows) = roster05.toList.drop 1152 := by
  unfold suffix012
  apply align_four_floor_final_slice
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part1152.aligned
  · rw [roster_size] <;> decide

def suffix011 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part1056.records.{u,v} ++ suffix012.{u,v}

theorem suffix011_aligned : (suffix011.{u,v}).map (·.rows) = roster05.toList.drop 1056 := by
  unfold suffix011
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part1056.aligned
  · exact suffix012_aligned

def suffix010 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part0960.records.{u,v} ++ suffix011.{u,v}

theorem suffix010_aligned : (suffix010.{u,v}).map (·.rows) = roster05.toList.drop 960 := by
  unfold suffix010
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part0960.aligned
  · exact suffix011_aligned

def suffix009 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part0864.records.{u,v} ++ suffix010.{u,v}

theorem suffix009_aligned : (suffix009.{u,v}).map (·.rows) = roster05.toList.drop 864 := by
  unfold suffix009
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part0864.aligned
  · exact suffix010_aligned

def suffix008 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part0768.records.{u,v} ++ suffix009.{u,v}

theorem suffix008_aligned : (suffix008.{u,v}).map (·.rows) = roster05.toList.drop 768 := by
  unfold suffix008
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part0768.aligned
  · exact suffix009_aligned

def suffix007 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part0672.records.{u,v} ++ suffix008.{u,v}

theorem suffix007_aligned : (suffix007.{u,v}).map (·.rows) = roster05.toList.drop 672 := by
  unfold suffix007
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part0672.aligned
  · exact suffix008_aligned

def suffix006 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part0576.records.{u,v} ++ suffix007.{u,v}

theorem suffix006_aligned : (suffix006.{u,v}).map (·.rows) = roster05.toList.drop 576 := by
  unfold suffix006
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part0576.aligned
  · exact suffix007_aligned

def suffix005 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part0480.records.{u,v} ++ suffix006.{u,v}

theorem suffix005_aligned : (suffix005.{u,v}).map (·.rows) = roster05.toList.drop 480 := by
  unfold suffix005
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part0480.aligned
  · exact suffix006_aligned

def suffix004 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part0384.records.{u,v} ++ suffix005.{u,v}

theorem suffix004_aligned : (suffix004.{u,v}).map (·.rows) = roster05.toList.drop 384 := by
  unfold suffix004
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part0384.aligned
  · exact suffix005_aligned

def suffix003 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part0288.records.{u,v} ++ suffix004.{u,v}

theorem suffix003_aligned : (suffix003.{u,v}).map (·.rows) = roster05.toList.drop 288 := by
  unfold suffix003
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part0288.aligned
  · exact suffix004_aligned

def suffix002 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part0192.records.{u,v} ++ suffix003.{u,v}

theorem suffix002_aligned : (suffix002.{u,v}).map (·.rows) = roster05.toList.drop 192 := by
  unfold suffix002
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part0192.aligned
  · exact suffix003_aligned

def suffix001 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part0096.records.{u,v} ++ suffix002.{u,v}

theorem suffix001_aligned : (suffix001.{u,v}).map (·.rows) = roster05.toList.drop 96 := by
  unfold suffix001
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part0096.aligned
  · exact suffix002_aligned

def suffix000 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part0000.records.{u,v} ++ suffix001.{u,v}

theorem suffix000_aligned : (suffix000.{u,v}).map (·.rows) = roster05.toList.drop 0 := by
  unfold suffix000
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05Part0000.aligned
  · exact suffix001_aligned

theorem source_ge_three_of_roster05_row
    {r : Rows} (member : r ∈ roster05) (order : StrictOrder 12 r)
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {Q : Type v} [PartialOrder Q] (weak : IsWeakPoint x) (diagram : WeakDeletionOrderRetract x Q)
    (iso : CategoryOrder order ≃o Q) {a : Nat}
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet Q) 4) : 3 ≤ a := by
  have alignment : roster05.toList = (suffix000.{u,v}).map (·.rows) := by
    simpa only [List.drop_zero] using (suffix000_aligned.{u,v}).symm
  exact source_ge_three_of_aligned_four_floor_roster alignment
    (Array.mem_toList_iff.mpr member) order weak diagram iso before after

#print axioms source_ge_three_of_roster05_row

end FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster05
