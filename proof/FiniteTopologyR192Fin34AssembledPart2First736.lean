module

public import FiniteTopologyR192LayoutListChecks
public import FiniteTopologyR192Fin34AssembledPart2First416
public import FiniteTopologyR192IndexedAttachmentPart2Gate18416To18544
public import FiniteTopologyR192IndexedAttachmentPart2Gate18544To18640
public import FiniteTopologyR192OriginalFin34Part2Gate18640To18736
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0008To0016
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0016To0024
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0024To0032
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0032To0040
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0040To0048
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0048To0056
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0056To0064
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0064To0072
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0072To0080
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0080To0088
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0088To0096
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

set_option maxRecDepth 45000

theorem original_checked_part2_window_18416_18544 :
    ((third.drop 416).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [original_residual_part2_window_18416_18544]
  have row0013 : indexedFinalGate [3120, 4072, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0013
  have row0014 : indexedFinalGate [3632, 4072, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0014
  have row0015 : indexedFinalGate [3632, 4072, 4056, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0015
  have row0016 : indexedFinalGate [3632, 4072, 4056, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0016
  have row0017 : indexedFinalGate [3632, 4072, 4056, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0017
  have row0018 : indexedFinalGate [3632, 4072, 4056, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0018
  have row0019 : indexedFinalGate [3888, 4072, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0019
  have row0020 : indexedFinalGate [3888, 4072, 4056, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0020
  have row0021 : indexedFinalGate [3888, 4072, 4056, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0021
  have row0022 : indexedFinalGate [3888, 4072, 4056, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0022
  have row0023 : indexedFinalGate [3888, 4072, 4056, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0023
  have row0024 : indexedFinalGate [3888, 4072, 4056, 768, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0024
  have row0025 : indexedFinalGate [3888, 4072, 4056, 2816, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0025
  have row0026 : indexedFinalGate [3888, 4072, 4056, 2304, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0026
  have row0027 : indexedFinalGate [3888, 4072, 4056, 3328, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0027
  have row0028 : indexedFinalGate [3888, 4072, 4056, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0028
  have row0029 : indexedFinalGate [3888, 4072, 4056, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0029
  have row0030 : indexedFinalGate [4016, 4072, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0030
  have row0031 : indexedFinalGate [4016, 4072, 4056, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0031
  have row0032 : indexedFinalGate [4016, 4072, 4056, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0032
  have row0033 : indexedFinalGate [4016, 4072, 4056, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0033
  have row0034 : indexedFinalGate [4016, 4072, 4056, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0034
  have row0035 : indexedFinalGate [4016, 4072, 4056, 768, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0035
  have row0036 : indexedFinalGate [4016, 4072, 4056, 2816, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0036
  have row0037 : indexedFinalGate [4016, 4072, 4056, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0037
  have row0038 : indexedFinalGate [4016, 4072, 4056, 2304, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0038
  have row0039 : indexedFinalGate [4016, 4072, 4056, 3328, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0039
  have row0040 : indexedFinalGate [4016, 4072, 4056, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0040
  have row0041 : indexedFinalGate [4016, 4072, 4056, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0041
  have row0042 : indexedFinalGate [4016, 4072, 4056, 896, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0042
  have row0043 : indexedFinalGate [4016, 4072, 4056, 2944, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0043
  have row0044 : indexedFinalGate [4016, 4072, 4056, 3968, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0044
  have row0045 : indexedFinalGate [4016, 4072, 4056, 384, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0045
  have row0046 : indexedFinalGate [4016, 4072, 4056, 2432, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0046
  have row0047 : indexedFinalGate [4016, 4072, 4056, 2176, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0047
  have row0048 : indexedFinalGate [4016, 4072, 4056, 3200, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0048
  have row0049 : indexedFinalGate [4016, 4072, 4056, 3072, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0049
  have row0050 : indexedFinalGate [4016, 4072, 4056, 3584, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0050
  have row0051 : indexedFinalGate [4080, 4072, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0051
  have row0052 : indexedFinalGate [4080, 4072, 4056, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0052
  have row0053 : indexedFinalGate [4080, 4072, 4056, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0053
  simp only [residualRowsPart2Window18416, List.all_cons, List.all_nil,
    row0013, row0014, row0015, row0016, row0017, row0018, row0019, row0020, row0021, row0022, row0023, row0024, row0025, row0026, row0027, row0028, row0029, row0030, row0031, row0032, row0033, row0034, row0035, row0036, row0037, row0038, row0039, row0040, row0041, row0042, row0043, row0044, row0045, row0046, row0047, row0048, row0049, row0050, row0051, row0052, row0053, Bool.true_and]

#print axioms original_checked_part2_window_18416_18544

theorem original_checked_part2_window_18544_18640 :
    ((third.drop 544).take 96).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [original_residual_part2_window_18544_18640]
  have row0054 : indexedFinalGate [4080, 4072, 4056, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0054
  have row0055 : indexedFinalGate [4080, 4072, 4056, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0055
  have row0056 : indexedFinalGate [4080, 4072, 4056, 768, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0056
  have row0057 : indexedFinalGate [4080, 4072, 4056, 2816, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0057
  have row0058 : indexedFinalGate [4080, 4072, 4056, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0058
  have row0059 : indexedFinalGate [4080, 4072, 4056, 2304, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0059
  have row0060 : indexedFinalGate [4080, 4072, 4056, 3328, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0060
  have row0061 : indexedFinalGate [4080, 4072, 4056, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0061
  have row0062 : indexedFinalGate [4080, 4072, 4056, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0062
  have row0063 : indexedFinalGate [4080, 4072, 4056, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0063
  have row0064 : indexedFinalGate [4080, 4072, 4056, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0064
  have row0065 : indexedFinalGate [4080, 4072, 4056, 896, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0065
  have row0066 : indexedFinalGate [4080, 4072, 4056, 2944, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0066
  have row0067 : indexedFinalGate [4080, 4072, 4056, 3968, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0067
  have row0068 : indexedFinalGate [4080, 4072, 4056, 384, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0068
  have row0069 : indexedFinalGate [4080, 4072, 4056, 2432, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0069
  have row0070 : indexedFinalGate [4080, 4072, 4056, 3456, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0070
  have row0071 : indexedFinalGate [4080, 4072, 4056, 3968, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0071
  have row0072 : indexedFinalGate [4080, 4072, 4056, 2176, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0072
  have row0073 : indexedFinalGate [4080, 4072, 4056, 3200, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0073
  have row0074 : indexedFinalGate [4080, 4072, 4056, 3712, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0074
  have row0075 : indexedFinalGate [4080, 4072, 4056, 3072, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0075
  have row0076 : indexedFinalGate [4080, 4072, 4056, 3584, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0076
  have row0077 : indexedFinalGate [4080, 4072, 4056, 960, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0077
  have row0078 : indexedFinalGate [4080, 4072, 4056, 3008, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0078
  have row0079 : indexedFinalGate [4080, 4072, 4056, 4032, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0079
  have row0080 : indexedFinalGate [4080, 4072, 4056, 448, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0080
  have row0081 : indexedFinalGate [4080, 4072, 4056, 2496, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0081
  have row0082 : indexedFinalGate [4080, 4072, 4056, 3520, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0082
  have row0083 : indexedFinalGate [4080, 4072, 4056, 4032, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0083
  have row0084 : indexedFinalGate [4080, 4072, 4056, 192, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0084
  have row0085 : indexedFinalGate [4080, 4072, 4056, 2240, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0085
  have row0086 : indexedFinalGate [4080, 4072, 4056, 3264, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0086
  have row0087 : indexedFinalGate [4080, 4072, 4056, 2112, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0087
  have row0088 : indexedFinalGate [4080, 4072, 4056, 3136, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0088
  have row0089 : indexedFinalGate [4080, 4072, 4056, 3072, 4032, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0089
  have row0090 : indexedFinalGate [4080, 4072, 4056, 3584, 4032, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0090
  simp only [residualRowsPart2Window18544, List.all_cons, List.all_nil,
    row0054, row0055, row0056, row0057, row0058, row0059, row0060, row0061, row0062, row0063, row0064, row0065, row0066, row0067, row0068, row0069, row0070, row0071, row0072, row0073, row0074, row0075, row0076, row0077, row0078, row0079, row0080, row0081, row0082, row0083, row0084, row0085, row0086, row0087, row0088, row0089, row0090, Bool.true_and]

#print axioms original_checked_part2_window_18544_18640

/-- The first 736 original rows of the third Fin34 partition. -/
theorem original_checked_part2_prefix_736 :
    (third.take 736).all coveredCached = true := by
  have through544 : (third.take 544).all coveredCached = true := by
    simpa only [show (416 + 128 : Nat) = 544 by rfl] using
      all_take_add third coveredCached (first := 416) (width := 128)
        original_checked_part2_prefix_416 original_checked_part2_window_18416_18544
  have through640 : (third.take 640).all coveredCached = true := by
    simpa only [show (544 + 96 : Nat) = 640 by rfl] using
      all_take_add third coveredCached (first := 544) (width := 96)
        through544 original_checked_part2_window_18544_18640
  simpa only [show (640 + 96 : Nat) = 736 by rfl] using
    all_take_add third coveredCached (first := 640) (width := 96)
      through640 original_checked_part2_window_18640_18736

#print axioms original_checked_part2_prefix_736

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
