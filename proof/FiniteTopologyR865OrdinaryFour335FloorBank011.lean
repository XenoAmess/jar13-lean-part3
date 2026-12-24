module

public import FiniteTopologyTwelveSharpFourShape335WideBlock011Data
public import FiniteTopologyLSWeakDeletionHighTargetGapTwoPilotRow
public import FiniteTopologyR865OrdinaryFour335FloorBank011Part000
public import FiniteTopologyR865OrdinaryFour335FloorBank011Part001
public import FiniteTopologyR865OrdinaryFour335FloorBank011Part002
public import FiniteTopologyR865OrdinaryFour335FloorBank011Part003
public import FiniteTopologyR865OrdinaryFour335FloorBank011Part004
public import FiniteTopologyR865OrdinaryFour335FloorBank011Part005
public import FiniteTopologyR865OrdinaryFour335FloorBank011Part006
public import FiniteTopologyR865OrdinaryFour335FloorBank011Part007
public import FiniteTopologyR865OrdinaryFour335FloorBank011Part008
public import FiniteTopologyR865OrdinaryFour335FloorBank011Part009
public import FiniteTopologyR865OrdinaryFour335FloorBank011Part010
public import FiniteTopologyR865OrdinaryFour335FloorBank011Part011
public import FiniteTopologyR865OrdinaryFour335FloorBank011Part012
public import FiniteTopologyR865OrdinaryFour335FloorBank011Part013
public import FiniteTopologyR865OrdinaryFour335FloorBank011Part014
public import FiniteTopologyR865OrdinaryFour335FloorBank011Part015
public import FiniteTopologyR865OrdinaryFour335FloorBank011Part016
public import FiniteTopologyR865OrdinaryFour335FloorBank011Part017

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour335.Bank011

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def rows : List GapTwoPilotRow :=
  Part000.rows ++ Part001.rows ++ Part002.rows ++ Part003.rows ++ Part004.rows ++ Part005.rows ++ Part006.rows ++ Part007.rows ++ Part008.rows ++ Part009.rows ++ Part010.rows ++ Part011.rows ++ Part012.rows ++ Part013.rows ++ Part014.rows ++ Part015.rows ++ Part016.rows ++ Part017.rows

theorem rows_checked : rows.all (GapTwoPilotRow.check 4) = true := by
  simp [rows, Part000.rows_checked, Part001.rows_checked, Part002.rows_checked, Part003.rows_checked, Part004.rows_checked, Part005.rows_checked, Part006.rows_checked, Part007.rows_checked, Part008.rows_checked, Part009.rows_checked, Part010.rows_checked, Part011.rows_checked, Part012.rows_checked, Part013.rows_checked, Part014.rows_checked, Part015.rows_checked, Part016.rows_checked, Part017.rows_checked]

theorem rows_width : rows.all (fun w => w.rows.length == 11) = true := by
  simp [rows, Part000.rows_width, Part001.rows_width, Part002.rows_width, Part003.rows_width, Part004.rows_width, Part005.rows_width, Part006.rows_width, Part007.rows_width, Part008.rows_width, Part009.rows_width, Part010.rows_width, Part011.rows_width, Part012.rows_width, Part013.rows_width, Part014.rows_width, Part015.rows_width, Part016.rows_width, Part017.rows_width]

theorem agreement : FiniteTopology.SortedLayerCatalogue.Shape335WideBlock011.bank.representatives.toList = rows.map (·.rows) := by
  decide +kernel

#print axioms rows_checked
#print axioms rows_width
#print axioms agreement

end FiniteTopology.HighTarget.R865OrdinaryFour335.Bank011
