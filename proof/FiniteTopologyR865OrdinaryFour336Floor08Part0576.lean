module

public import FiniteTopologyR865OrdinaryFour336FloorRecord
public import FiniteTopologySharpRise336Roster08
public import FiniteTopologySharpRise336TypedRecords0101

@[expose] public section

namespace FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster08Part0576

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open FiniteTopology.Shape336Light

universe u v

def row000 : FourFloorRecord.{u,v} :=
  FourFloorRecord.ofCheckedFive Batch0101.entry007 Batch0101.entry007_checked (by decide +kernel)

def row001 : FourFloorRecord.{u,v} :=
  FourFloorRecord.ofCheckedFive Batch0101.entry008 Batch0101.entry008_checked (by decide +kernel)

def records : List FourFloorRecord.{u,v} :=
  [row000, row001]

theorem aligned : (records.{u,v}).map (·.rows) =
    (roster08.toList.drop 576).take 2 := by
  decide +kernel

#print axioms records
#print axioms aligned

end FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster08Part0576
