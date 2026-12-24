module

public import FiniteTopologyR192LayoutListChecks
public import FiniteTopologyR192Fin34AssembledPart1First512
public import FiniteTopologyR192IndexedAttachmentPart1Gate9512To9608
public import FiniteTopologyR192Fin34CheckedRemainderPart1Rows0060To0064
public import FiniteTopologyR192Fin34CheckedRemainderPart1Rows0064To0072
public import FiniteTopologyR192Fin34CheckedRemainderPart1Rows0072To0080
public import FiniteTopologyR192Fin34CheckedRemainderPart1Rows0080To0088
public import FiniteTopologyR192Fin34CheckedRemainderPart1Rows0088To0096
public import FiniteTopologyR192Fin34CheckedRemainderPart1Rows0096To0104
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

set_option maxRecDepth 45000

theorem original_checked_part1_window_9512_9608 :
    ((second.drop 512).take 96).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [original_residual_part1_window_9512_9608]
  have row0062 : indexedFinalGate [4056, 4080, 4072, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0062
  have row0063 : indexedFinalGate [4056, 4080, 4072, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0063
  have row0064 : indexedFinalGate [4056, 4080, 4072, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0064
  have row0065 : indexedFinalGate [4056, 4080, 4072, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0065
  have row0066 : indexedFinalGate [4056, 4080, 4072, 768, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0066
  have row0067 : indexedFinalGate [4056, 4080, 4072, 2816, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0067
  have row0068 : indexedFinalGate [4056, 4080, 4072, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0068
  have row0069 : indexedFinalGate [4056, 4080, 4072, 2304, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0069
  have row0070 : indexedFinalGate [4056, 4080, 4072, 3328, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0070
  have row0071 : indexedFinalGate [4056, 4080, 4072, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0071
  have row0072 : indexedFinalGate [4056, 4080, 4072, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0072
  have row0073 : indexedFinalGate [4056, 4080, 4072, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0073
  have row0074 : indexedFinalGate [4056, 4080, 4072, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0074
  have row0075 : indexedFinalGate [4056, 4080, 4072, 896, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0075
  have row0076 : indexedFinalGate [4056, 4080, 4072, 2944, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0076
  have row0077 : indexedFinalGate [4056, 4080, 4072, 3968, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0077
  have row0078 : indexedFinalGate [4056, 4080, 4072, 384, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0078
  have row0079 : indexedFinalGate [4056, 4080, 4072, 2432, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0079
  have row0080 : indexedFinalGate [4056, 4080, 4072, 3456, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0080
  have row0081 : indexedFinalGate [4056, 4080, 4072, 3968, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0081
  have row0082 : indexedFinalGate [4056, 4080, 4072, 2176, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0082
  have row0083 : indexedFinalGate [4056, 4080, 4072, 3200, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0083
  have row0084 : indexedFinalGate [4056, 4080, 4072, 3712, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0084
  have row0085 : indexedFinalGate [4056, 4080, 4072, 3072, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0085
  have row0086 : indexedFinalGate [4056, 4080, 4072, 3584, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0086
  have row0087 : indexedFinalGate [4056, 4080, 4072, 960, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0087
  have row0088 : indexedFinalGate [4056, 4080, 4072, 3008, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0088
  have row0089 : indexedFinalGate [4056, 4080, 4072, 4032, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0089
  have row0090 : indexedFinalGate [4056, 4080, 4072, 448, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0090
  have row0091 : indexedFinalGate [4056, 4080, 4072, 2496, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0091
  have row0092 : indexedFinalGate [4056, 4080, 4072, 3520, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0092
  have row0093 : indexedFinalGate [4056, 4080, 4072, 4032, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0093
  have row0094 : indexedFinalGate [4056, 4080, 4072, 192, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0094
  have row0095 : indexedFinalGate [4056, 4080, 4072, 2240, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0095
  have row0096 : indexedFinalGate [4056, 4080, 4072, 3264, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0096
  have row0097 : indexedFinalGate [4056, 4080, 4072, 2112, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0097
  have row0098 : indexedFinalGate [4056, 4080, 4072, 3136, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0098
  have row0099 : indexedFinalGate [4056, 4080, 4072, 3072, 4032, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0099
  have row0100 : indexedFinalGate [4056, 4080, 4072, 3584, 4032, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0100
  simp only [residualRowsPart1Window9512, List.all_cons, List.all_nil,
    row0062, row0063, row0064, row0065, row0066, row0067, row0068, row0069, row0070, row0071, row0072, row0073, row0074, row0075, row0076, row0077, row0078, row0079, row0080, row0081, row0082, row0083, row0084, row0085, row0086, row0087, row0088, row0089, row0090, row0091, row0092, row0093, row0094, row0095, row0096, row0097, row0098, row0099, row0100, Bool.true_and]

#print axioms original_checked_part1_window_9512_9608

/-- The first 608 original rows of the second Fin34 partition. -/
theorem original_checked_part1_prefix_608 :
    (second.take 608).all coveredCached = true := by
  simpa only [show (512 + 96 : Nat) = 608 by rfl] using
    all_take_add second coveredCached (first := 512) (width := 96)
      original_checked_part1_prefix_512 original_checked_part1_window_9512_9608

#print axioms original_checked_part1_prefix_608

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
