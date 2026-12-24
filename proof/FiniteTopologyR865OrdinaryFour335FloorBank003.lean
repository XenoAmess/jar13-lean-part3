module

public import FiniteTopologyTwelveSharpFourShape335WideBlock003Data
public import FiniteTopologyLSWeakDeletionHighTargetGapTwoPilotRow

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour335.Bank003

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def rows : List GapTwoPilotRow :=
  []

theorem rows_checked : rows.all (GapTwoPilotRow.check 4) = true := by
  simp [rows]

theorem rows_width : rows.all (fun w => w.rows.length == 11) = true := by
  simp [rows]

theorem agreement : FiniteTopology.SortedLayerCatalogue.Shape335WideBlock003.bank.representatives.toList = rows.map (·.rows) := by
  decide +kernel

#print axioms rows_checked
#print axioms rows_width
#print axioms agreement

end FiniteTopology.HighTarget.R865OrdinaryFour335.Bank003
