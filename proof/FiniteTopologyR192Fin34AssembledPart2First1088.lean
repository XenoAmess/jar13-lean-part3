module

public import FiniteTopologyR192LayoutListChecks
public import FiniteTopologyR192Fin34AssembledPart2First736
public import FiniteTopologyR192IndexedAttachmentPart2Gate18736To18800
public import FiniteTopologyR192OriginalFin34Part2Gate18800To18864
public import FiniteTopologyR192IndexedAttachmentPart2Gate18864To18992
public import FiniteTopologyR192OriginalFin34Part2Gate18992To19088
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0088To0096
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0096To0104
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0104To0112
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0112To0120
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0120To0128
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0128To0136
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0136To0144
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

set_option maxRecDepth 45000

theorem original_checked_part2_window_18736_18800 :
    ((third.drop 736).take 64).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [original_residual_part2_window_18736_18800]
  have row0091 : indexedFinalGate [3184, 3976, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0091
  have row0092 : indexedFinalGate [3696, 3976, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0092
  have row0093 : indexedFinalGate [3696, 3976, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0093
  have row0094 : indexedFinalGate [3696, 3976, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0094
  simp only [residualRowsPart2Window18736, List.all_cons, List.all_nil,
    row0091, row0092, row0093, row0094, Bool.true_and]

#print axioms original_checked_part2_window_18736_18800

theorem original_checked_part2_window_18864_18992 :
    ((third.drop 864).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [original_residual_part2_window_18864_18992]
  have row0095 : indexedFinalGate [3120, 4040, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0095
  have row0096 : indexedFinalGate [3632, 4040, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0096
  have row0097 : indexedFinalGate [3632, 4040, 4088, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0097
  have row0098 : indexedFinalGate [3632, 4040, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0098
  have row0099 : indexedFinalGate [3632, 4040, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0099
  have row0100 : indexedFinalGate [3632, 4040, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0100
  have row0101 : indexedFinalGate [3888, 4040, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0101
  have row0102 : indexedFinalGate [3888, 4040, 4088, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0102
  have row0103 : indexedFinalGate [3888, 4040, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0103
  have row0104 : indexedFinalGate [3888, 4040, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0104
  have row0105 : indexedFinalGate [3888, 4040, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0105
  have row0106 : indexedFinalGate [3888, 4040, 4088, 768, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0106
  have row0107 : indexedFinalGate [3888, 4040, 4088, 2816, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0107
  have row0108 : indexedFinalGate [3888, 4040, 4088, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0108
  have row0109 : indexedFinalGate [3888, 4040, 4088, 2304, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0109
  have row0110 : indexedFinalGate [3888, 4040, 4088, 3328, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0110
  have row0111 : indexedFinalGate [3888, 4040, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0111
  have row0112 : indexedFinalGate [3888, 4040, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0112
  have row0113 : indexedFinalGate [4016, 4040, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0113
  have row0114 : indexedFinalGate [4016, 4040, 4088, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0114
  have row0115 : indexedFinalGate [4016, 4040, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0115
  have row0116 : indexedFinalGate [4016, 4040, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0116
  have row0117 : indexedFinalGate [4016, 4040, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0117
  have row0118 : indexedFinalGate [4016, 4040, 4088, 768, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0118
  have row0119 : indexedFinalGate [4016, 4040, 4088, 2816, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0119
  have row0120 : indexedFinalGate [4016, 4040, 4088, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0120
  have row0121 : indexedFinalGate [4016, 4040, 4088, 2304, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0121
  have row0122 : indexedFinalGate [4016, 4040, 4088, 3328, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0122
  have row0123 : indexedFinalGate [4016, 4040, 4088, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0123
  have row0124 : indexedFinalGate [4016, 4040, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0124
  have row0125 : indexedFinalGate [4016, 4040, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0125
  have row0126 : indexedFinalGate [4016, 4040, 4088, 896, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0126
  have row0127 : indexedFinalGate [4016, 4040, 4088, 2944, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0127
  have row0128 : indexedFinalGate [4016, 4040, 4088, 3968, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0128
  have row0129 : indexedFinalGate [4016, 4040, 4088, 384, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0129
  have row0130 : indexedFinalGate [4016, 4040, 4088, 2432, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0130
  have row0131 : indexedFinalGate [4016, 4040, 4088, 3456, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0131
  have row0132 : indexedFinalGate [4016, 4040, 4088, 3968, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0132
  have row0133 : indexedFinalGate [4016, 4040, 4088, 2176, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0133
  have row0134 : indexedFinalGate [4016, 4040, 4088, 3200, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0134
  have row0135 : indexedFinalGate [4016, 4040, 4088, 3072, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0135
  have row0136 : indexedFinalGate [4016, 4040, 4088, 3584, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0136
  simp only [residualRowsPart2Window18864, List.all_cons, List.all_nil,
    row0095, row0096, row0097, row0098, row0099, row0100, row0101, row0102, row0103, row0104, row0105, row0106, row0107, row0108, row0109, row0110, row0111, row0112, row0113, row0114, row0115, row0116, row0117, row0118, row0119, row0120, row0121, row0122, row0123, row0124, row0125, row0126, row0127, row0128, row0129, row0130, row0131, row0132, row0133, row0134, row0135, row0136, Bool.true_and]

#print axioms original_checked_part2_window_18864_18992

/-- The first 1,088 original rows of the third Fin34 partition. -/
theorem original_checked_part2_prefix_1088 :
    (third.take 1088).all coveredCached = true := by
  have through800 : (third.take 800).all coveredCached = true := by
    simpa only [show (736 + 64 : Nat) = 800 by rfl] using
      all_take_add third coveredCached (first := 736) (width := 64)
        original_checked_part2_prefix_736 original_checked_part2_window_18736_18800
  have through864 : (third.take 864).all coveredCached = true := by
    simpa only [show (800 + 64 : Nat) = 864 by rfl] using
      all_take_add third coveredCached (first := 800) (width := 64)
        through800 original_checked_part2_window_18800_18864
  have through992 : (third.take 992).all coveredCached = true := by
    simpa only [show (864 + 128 : Nat) = 992 by rfl] using
      all_take_add third coveredCached (first := 864) (width := 128)
        through864 original_checked_part2_window_18864_18992
  simpa only [show (992 + 96 : Nat) = 1088 by rfl] using
    all_take_add third coveredCached (first := 992) (width := 96)
      through992 original_checked_part2_window_18992_19088

#print axioms original_checked_part2_prefix_1088

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
