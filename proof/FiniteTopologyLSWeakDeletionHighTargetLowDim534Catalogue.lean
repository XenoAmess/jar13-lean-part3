module

public import FiniteTopologyLSWeakDeletionHighTargetGapTwoDisconnectedRetract
public import FiniteTopologyLSWeakDeletionHighTargetGapTwoDisconnectionMask
public import FiniteTopologyLSWeakDeletionHighTargetLowDimensionalPairGraph
public import FiniteTopologyLSWeakDeletionHighTargetLowDim534Rows0
public import FiniteTopologyLSWeakDeletionHighTargetLowDim534Rows1
public import FiniteTopologyLSWeakDeletionHighTargetLowDim534Rows2
public import FiniteTopologyLSWeakDeletionHighTargetLowDim534Rows3
public import FiniteTopologyLSWeakDeletionHighTargetLowDim534Rows4
public import FiniteTopologyLSWeakDeletionHighTargetLowDim534Rows5

@[expose] public section

namespace FiniteTopology.HighTarget
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def lowDim534Rows : List GapTwoPilotRow := lowDim534Rows0 ++ lowDim534Rows1 ++ lowDim534Rows2 ++ lowDim534Rows3 ++ lowDim534Rows4 ++ lowDim534Rows5
def lowDim534Cuts : List (Rows × Nat) := [([3296, 3296, 768, 768, 3072, 3072, 3072, 3072, 0, 0, 0, 0], 3315), ([3296, 3296, 768, 768, 768, 3072, 3072, 3072, 0, 0, 0, 0], 3299), ([3168, 3232, 3264, 768, 768, 3072, 3072, 3072, 0, 0, 0, 0], 3303), ([3296, 3232, 3264, 768, 768, 3072, 3072, 3072, 0, 0, 0, 0], 3303), ([3296, 3296, 3264, 768, 768, 3072, 3072, 3072, 0, 0, 0, 0], 3303), ([3296, 3296, 3296, 768, 768, 3072, 3072, 3072, 0, 0, 0, 0], 3303)]

def lowDim534Representatives : Array Rows :=
  (lowDim534Rows.map (·.rows) ++ lowDim534Cuts.map Prod.fst).toArray

theorem lowDim534Rows_checked : lowDim534Rows.all (GapTwoPilotRow.check 4) = true := by
  simp [lowDim534Rows, lowDim534Rows0_checked, lowDim534Rows1_checked, lowDim534Rows2_checked, lowDim534Rows3_checked, lowDim534Rows4_checked, lowDim534Rows5_checked]

theorem lowDim534Rows_width : lowDim534Rows.all (fun w => w.rows.length == 12) = true := by
  decide +kernel

theorem lowDim534Cuts_checked : lowDim534Cuts.all (fun (r,cut) => disconnectionCheck 12 r cut) = true := by
  have certified : lowDim534Cuts.all (fun (r,cut) => disconnectionMaskCheck 12 r cut) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro row listed
  exact disconnectionMaskCheck_sound (List.all_eq_true.mp certified row listed)

#print axioms lowDim534Rows_checked
#print axioms lowDim534Cuts_checked
end FiniteTopology.HighTarget
