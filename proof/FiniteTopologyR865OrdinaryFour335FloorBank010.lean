module

public import FiniteTopologyTwelveSharpFourShape335WideBlock010Data
public import FiniteTopologyLSWeakDeletionHighTargetGapTwoPilotRow
public import FiniteTopologyR865OrdinaryFour335FloorBank010Part000
public import FiniteTopologyR865OrdinaryFour335FloorBank010Part001
public import FiniteTopologyR865OrdinaryFour335FloorBank010Part002
public import FiniteTopologyR865OrdinaryFour335FloorBank010Part003
public import FiniteTopologyR865OrdinaryFour335FloorBank010Part004
public import FiniteTopologyR865OrdinaryFour335FloorBank010Part005
public import FiniteTopologyR865OrdinaryFour335FloorBank010Part006
public import FiniteTopologyR865OrdinaryFour335FloorBank010Part007
public import FiniteTopologyR865OrdinaryFour335FloorBank010Part008
public import FiniteTopologyR865OrdinaryFour335FloorBank010Part009
public import FiniteTopologyR865OrdinaryFour335FloorBank010Part010
public import FiniteTopologyR865OrdinaryFour335FloorBank010Part011
public import FiniteTopologyR865OrdinaryFour335FloorBank010Part012

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour335.Bank010

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def rows : List GapTwoPilotRow :=
  Part000.rows ++ Part001.rows ++ Part002.rows ++ Part003.rows ++ Part004.rows ++ Part005.rows ++ Part006.rows ++ Part007.rows ++ Part008.rows ++ Part009.rows ++ Part010.rows ++ Part011.rows ++ Part012.rows

theorem rows_checked : rows.all (GapTwoPilotRow.check 4) = true := by
  simp [rows, Part000.rows_checked, Part001.rows_checked, Part002.rows_checked, Part003.rows_checked, Part004.rows_checked, Part005.rows_checked, Part006.rows_checked, Part007.rows_checked, Part008.rows_checked, Part009.rows_checked, Part010.rows_checked, Part011.rows_checked, Part012.rows_checked]

theorem rows_width : rows.all (fun w => w.rows.length == 11) = true := by
  simp [rows, Part000.rows_width, Part001.rows_width, Part002.rows_width, Part003.rows_width, Part004.rows_width, Part005.rows_width, Part006.rows_width, Part007.rows_width, Part008.rows_width, Part009.rows_width, Part010.rows_width, Part011.rows_width, Part012.rows_width]

theorem agreement : FiniteTopology.SortedLayerCatalogue.Shape335WideBlock010.bank.representatives.toList = rows.map (·.rows) := by
  decide +kernel

#print axioms rows_checked
#print axioms rows_width
#print axioms agreement

end FiniteTopology.HighTarget.R865OrdinaryFour335.Bank010
