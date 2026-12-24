module

public import FiniteTopologyR865OrdinaryFour336RosterJoin
public import FiniteTopologySharpRise336Roster00
public import FiniteTopologyR865OrdinaryFour336Floor00Part0000
public import FiniteTopologyR865OrdinaryFour336Floor00Part0090
public import FiniteTopologyR865OrdinaryFour336Floor00Part0153
public import FiniteTopologyR865OrdinaryFour336Floor00Part0249
public import FiniteTopologyR865OrdinaryFour336Floor00Part0316
public import FiniteTopologyR865OrdinaryFour336Floor00Part0412
public import FiniteTopologyR865OrdinaryFour336Floor00Part0501

@[expose] public section

namespace FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster00

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Topology FiniteTopology.Shape336Light

universe u v

private theorem roster_size : roster00.toList.length = 587 := by decide +kernel

def suffix006 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster00Part0501.records.{u,v}

theorem suffix006_aligned : (suffix006.{u,v}).map (·.rows) = roster00.toList.drop 501 := by
  unfold suffix006
  apply align_four_floor_final_slice
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster00Part0501.aligned
  · rw [roster_size] <;> decide

def suffix005 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster00Part0412.records.{u,v} ++ suffix006.{u,v}

theorem suffix005_aligned : (suffix005.{u,v}).map (·.rows) = roster00.toList.drop 412 := by
  unfold suffix005
  apply append_aligned_four_floor_slices (width := 89)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster00Part0412.aligned
  · exact suffix006_aligned

def suffix004 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster00Part0316.records.{u,v} ++ suffix005.{u,v}

theorem suffix004_aligned : (suffix004.{u,v}).map (·.rows) = roster00.toList.drop 316 := by
  unfold suffix004
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster00Part0316.aligned
  · exact suffix005_aligned

def suffix003 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster00Part0249.records.{u,v} ++ suffix004.{u,v}

theorem suffix003_aligned : (suffix003.{u,v}).map (·.rows) = roster00.toList.drop 249 := by
  unfold suffix003
  apply append_aligned_four_floor_slices (width := 67)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster00Part0249.aligned
  · exact suffix004_aligned

def suffix002 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster00Part0153.records.{u,v} ++ suffix003.{u,v}

theorem suffix002_aligned : (suffix002.{u,v}).map (·.rows) = roster00.toList.drop 153 := by
  unfold suffix002
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster00Part0153.aligned
  · exact suffix003_aligned

def suffix001 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster00Part0090.records.{u,v} ++ suffix002.{u,v}

theorem suffix001_aligned : (suffix001.{u,v}).map (·.rows) = roster00.toList.drop 90 := by
  unfold suffix001
  apply append_aligned_four_floor_slices (width := 63)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster00Part0090.aligned
  · exact suffix002_aligned

def suffix000 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster00Part0000.records.{u,v} ++ suffix001.{u,v}

theorem suffix000_aligned : (suffix000.{u,v}).map (·.rows) = roster00.toList.drop 0 := by
  unfold suffix000
  apply append_aligned_four_floor_slices (width := 90)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster00Part0000.aligned
  · exact suffix001_aligned

theorem source_ge_three_of_roster00_row
    {r : Rows} (member : r ∈ roster00) (order : StrictOrder 12 r)
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {Q : Type v} [PartialOrder Q] (weak : IsWeakPoint x) (diagram : WeakDeletionOrderRetract x Q)
    (iso : CategoryOrder order ≃o Q) {a : Nat}
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet Q) 4) : 3 ≤ a := by
  have alignment : roster00.toList = (suffix000.{u,v}).map (·.rows) := by
    simpa only [List.drop_zero] using (suffix000_aligned.{u,v}).symm
  exact source_ge_three_of_aligned_four_floor_roster alignment
    (Array.mem_toList_iff.mpr member) order weak diagram iso before after

#print axioms source_ge_three_of_roster00_row

end FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster00
