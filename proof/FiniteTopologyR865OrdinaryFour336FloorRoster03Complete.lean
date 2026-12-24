module

public import FiniteTopologyR865OrdinaryFour336RosterJoin
public import FiniteTopologySharpRise336Roster03
public import FiniteTopologyR865OrdinaryFour336Floor03Part0000
public import FiniteTopologyR865OrdinaryFour336Floor03Part0096

@[expose] public section

namespace FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster03

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Topology FiniteTopology.Shape336Light

universe u v

private theorem roster_size : roster03.toList.length = 174 := by decide +kernel

def suffix001 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster03Part0096.records.{u,v}

theorem suffix001_aligned : (suffix001.{u,v}).map (·.rows) = roster03.toList.drop 96 := by
  unfold suffix001
  apply align_four_floor_final_slice
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster03Part0096.aligned
  · rw [roster_size] <;> decide

def suffix000 : List FourFloorRecord.{u,v} :=
  FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster03Part0000.records.{u,v} ++ suffix001.{u,v}

theorem suffix000_aligned : (suffix000.{u,v}).map (·.rows) = roster03.toList.drop 0 := by
  unfold suffix000
  apply append_aligned_four_floor_slices (width := 96)
  · exact FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster03Part0000.aligned
  · exact suffix001_aligned

theorem source_ge_three_of_roster03_row
    {r : Rows} (member : r ∈ roster03) (order : StrictOrder 12 r)
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {Q : Type v} [PartialOrder Q] (weak : IsWeakPoint x) (diagram : WeakDeletionOrderRetract x Q)
    (iso : CategoryOrder order ≃o Q) {a : Nat}
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet Q) 4) : 3 ≤ a := by
  have alignment : roster03.toList = (suffix000.{u,v}).map (·.rows) := by
    simpa only [List.drop_zero] using (suffix000_aligned.{u,v}).symm
  exact source_ge_three_of_aligned_four_floor_roster alignment
    (Array.mem_toList_iff.mpr member) order weak diagram iso before after

#print axioms source_ge_three_of_roster03_row

end FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster03
