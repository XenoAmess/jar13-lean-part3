module

public import FiniteTopologyR865OrdinaryFour336FloorRecord
public import FiniteTopologySharpRise336Roster09
public import FiniteTopologySharpRise336TypedRecords0107
public import FiniteTopologySharpRise336TypedRecords0108

@[expose] public section

namespace FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster09Part0096

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open FiniteTopology.Shape336Light

universe u v

def row000 : FourFloorRecord.{u,v} :=
  FourFloorRecord.ofCheckedFive Batch0107.entry091 Batch0107.entry091_checked (by decide +kernel)

def row001 : FourFloorRecord.{u,v} :=
  FourFloorRecord.ofCheckedFive Batch0107.entry092 Batch0107.entry092_checked (by decide +kernel)

def row002 : FourFloorRecord.{u,v} :=
  FourFloorRecord.ofCheckedFive Batch0107.entry093 Batch0107.entry093_checked (by decide +kernel)

def row003 : FourFloorRecord.{u,v} :=
  FourFloorRecord.ofCheckedFive Batch0107.entry094 Batch0107.entry094_checked (by decide +kernel)

def row004 : FourFloorRecord.{u,v} :=
  FourFloorRecord.ofCheckedFive Batch0107.entry095 Batch0107.entry095_checked (by decide +kernel)

def row005 : FourFloorRecord.{u,v} :=
  FourFloorRecord.ofCheckedFive Batch0108.entry000 Batch0108.entry000_checked (by decide +kernel)

def records : List FourFloorRecord.{u,v} :=
  [row000, row001, row002, row003, row004, row005]

theorem aligned : (records.{u,v}).map (·.rows) =
    (roster09.toList.drop 96).take 6 := by
  decide +kernel

#print axioms records
#print axioms aligned

end FiniteTopology.HighTarget.Shape336.OrdinaryFourRoster09Part0096
