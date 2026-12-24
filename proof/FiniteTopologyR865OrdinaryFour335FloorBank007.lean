module

public import FiniteTopologyTwelveSharpFourShape335WideBlock007Data
public import FiniteTopologyLSWeakDeletionHighTargetGapTwoPilotRow
public import FiniteTopologyR865OrdinaryFour335FloorBank007Part000
public import FiniteTopologyR865OrdinaryFour335FloorBank007Part001
public import FiniteTopologyR865OrdinaryFour335FloorBank007Part002
public import FiniteTopologyR865OrdinaryFour335FloorBank007Part003

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour335.Bank007

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def rows : List GapTwoPilotRow :=
  Part000.rows ++ Part001.rows ++ Part002.rows ++ Part003.rows

theorem rows_checked : rows.all (GapTwoPilotRow.check 4) = true := by
  simp [rows, Part000.rows_checked, Part001.rows_checked, Part002.rows_checked, Part003.rows_checked]

theorem rows_width : rows.all (fun w => w.rows.length == 11) = true := by
  simp [rows, Part000.rows_width, Part001.rows_width, Part002.rows_width, Part003.rows_width]

theorem agreement : FiniteTopology.SortedLayerCatalogue.Shape335WideBlock007.bank.representatives.toList = rows.map (·.rows) := by
  decide +kernel

#print axioms rows_checked
#print axioms rows_width
#print axioms agreement

end FiniteTopology.HighTarget.R865OrdinaryFour335.Bank007
