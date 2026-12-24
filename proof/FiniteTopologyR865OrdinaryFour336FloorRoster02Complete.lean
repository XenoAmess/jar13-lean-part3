module

public import FiniteTopologyR865OrdinaryFour336RosterJoin
public import FiniteTopologySharpRise336Roster02
public import FiniteTopologyR865OrdinaryFour336Floor02Part0000
public import FiniteTopologyR865OrdinaryFour336Floor02Part0096
public import FiniteTopologyR865OrdinaryFour336Floor02Part0184
public import FiniteTopologyR865OrdinaryFour336Floor02Part0280
public import FiniteTopologyR865OrdinaryFour336Floor02Part0376
public import FiniteTopologyR865OrdinaryFour336Floor02Part0472
public import FiniteTopologyR865OrdinaryFour336Floor02Part0568
public import FiniteTopologyR865OrdinaryFour336Floor02Part0664
public import FiniteTopologyR865OrdinaryFour336Floor02Part0760
public import FiniteTopologyR865OrdinaryFour336Floor02Part0856

@[expose] public section

namespace FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster02

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Topology FiniteTopology.Shape336Light

universe u v

private theorem roster_size : roster02.toList.length = 935 := by decide +kernel

def suffix009 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster02Part0856.records.{u,v}

theorem suffix009_aligned : (suffix009.{u,v}).map (·.rows) = roster02.toList.drop 856 := by
  unfold suffix009
  apply align_four_floor_final_slice
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster02Part0856.aligned
  · rw [roster_size] <;> decide

def suffix008 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster02Part0760.records.{u,v} ++ suffix009.{u,v}

theorem suffix008_aligned : (suffix008.{u,v}).map (·.rows) = roster02.toList.drop 760 := by
  unfold suffix008
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster02Part0760.aligned
  · exact suffix009_aligned

def suffix007 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster02Part0664.records.{u,v} ++ suffix008.{u,v}

theorem suffix007_aligned : (suffix007.{u,v}).map (·.rows) = roster02.toList.drop 664 := by
  unfold suffix007
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster02Part0664.aligned
  · exact suffix008_aligned

def suffix006 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster02Part0568.records.{u,v} ++ suffix007.{u,v}

theorem suffix006_aligned : (suffix006.{u,v}).map (·.rows) = roster02.toList.drop 568 := by
  unfold suffix006
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster02Part0568.aligned
  · exact suffix007_aligned

def suffix005 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster02Part0472.records.{u,v} ++ suffix006.{u,v}

theorem suffix005_aligned : (suffix005.{u,v}).map (·.rows) = roster02.toList.drop 472 := by
  unfold suffix005
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster02Part0472.aligned
  · exact suffix006_aligned

def suffix004 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster02Part0376.records.{u,v} ++ suffix005.{u,v}

theorem suffix004_aligned : (suffix004.{u,v}).map (·.rows) = roster02.toList.drop 376 := by
  unfold suffix004
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster02Part0376.aligned
  · exact suffix005_aligned

def suffix003 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster02Part0280.records.{u,v} ++ suffix004.{u,v}

theorem suffix003_aligned : (suffix003.{u,v}).map (·.rows) = roster02.toList.drop 280 := by
  unfold suffix003
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster02Part0280.aligned
  · exact suffix004_aligned

def suffix002 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster02Part0184.records.{u,v} ++ suffix003.{u,v}

theorem suffix002_aligned : (suffix002.{u,v}).map (·.rows) = roster02.toList.drop 184 := by
  unfold suffix002
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster02Part0184.aligned
  · exact suffix003_aligned

def suffix001 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster02Part0096.records.{u,v} ++ suffix002.{u,v}

theorem suffix001_aligned : (suffix001.{u,v}).map (·.rows) = roster02.toList.drop 96 := by
  unfold suffix001
  apply append_aligned_four_floor_slices (width := 88)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster02Part0096.aligned
  · exact suffix002_aligned

def suffix000 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster02Part0000.records.{u,v} ++ suffix001.{u,v}

theorem suffix000_aligned : (suffix000.{u,v}).map (·.rows) = roster02.toList.drop 0 := by
  unfold suffix000
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster02Part0000.aligned
  · exact suffix001_aligned

theorem source_ge_three_of_roster02_row
    {r : Rows} (member : r ∈ roster02) (order : StrictOrder 12 r)
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {Q : Type v} [PartialOrder Q] (weak : IsWeakPoint x) (diagram : WeakDeletionOrderRetract x Q)
    (iso : CategoryOrder order ≃o Q) {a : Nat}
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet Q) 4) : 3 ≤ a := by
  have alignment : roster02.toList = (suffix000.{u,v}).map (·.rows) := by
    simpa only [List.drop_zero] using (suffix000_aligned.{u,v}).symm
  exact source_ge_three_of_aligned_four_floor_roster alignment
    (Array.mem_toList_iff.mpr member) order weak diagram iso before after

#print axioms source_ge_three_of_roster02_row

end FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster02
