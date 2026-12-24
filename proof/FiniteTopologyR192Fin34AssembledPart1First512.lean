module

public import FiniteTopologyR192LayoutListChecks
public import FiniteTopologyR192Fin34AssembledPart1First256
public import FiniteTopologyR192OriginalFin34Part1Gate9256To9384
public import FiniteTopologyR192IndexedAttachmentPart1Gate9384To9512
public import FiniteTopologyR192Fin34CheckedRemainderPart1Rows0012To0020
public import FiniteTopologyR192Fin34CheckedRemainderPart1Rows0020To0028
public import FiniteTopologyR192Fin34CheckedRemainderPart1Rows0028To0036
public import FiniteTopologyR192Fin34CheckedRemainderPart1Rows0036To0044
public import FiniteTopologyR192Fin34CheckedRemainderPart1Rows0044To0052
public import FiniteTopologyR192Fin34CheckedRemainderPart1Rows0052To0060
public import FiniteTopologyR192Fin34CheckedRemainderPart1Rows0060To0064
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

set_option maxRecDepth 45000

theorem original_checked_part1_window_9384_9512 :
    ((second.drop 384).take 128).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [original_residual_part1_window_9384_9512]
  have row0017 : indexedFinalGate [3096, 4080, 4072, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0017
  have row0018 : indexedFinalGate [3608, 4080, 4072, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0018
  have row0019 : indexedFinalGate [3608, 4080, 4072, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0019
  have row0020 : indexedFinalGate [3608, 4080, 4072, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0020
  have row0021 : indexedFinalGate [3608, 4080, 4072, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0021
  have row0022 : indexedFinalGate [3608, 4080, 4072, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0022
  have row0023 : indexedFinalGate [3864, 4080, 4072, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0023
  have row0024 : indexedFinalGate [3864, 4080, 4072, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0024
  have row0025 : indexedFinalGate [3864, 4080, 4072, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0025
  have row0026 : indexedFinalGate [3864, 4080, 4072, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0026
  have row0027 : indexedFinalGate [3864, 4080, 4072, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0027
  have row0028 : indexedFinalGate [3864, 4080, 4072, 768, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0028
  have row0029 : indexedFinalGate [3864, 4080, 4072, 2816, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0029
  have row0030 : indexedFinalGate [3864, 4080, 4072, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0030
  have row0031 : indexedFinalGate [3864, 4080, 4072, 2304, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0031
  have row0032 : indexedFinalGate [3864, 4080, 4072, 3328, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0032
  have row0033 : indexedFinalGate [3864, 4080, 4072, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0033
  have row0034 : indexedFinalGate [3864, 4080, 4072, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0034
  have row0035 : indexedFinalGate [3864, 4080, 4072, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0035
  have row0036 : indexedFinalGate [3864, 4080, 4072, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0036
  have row0037 : indexedFinalGate [3992, 4080, 4072, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0037
  have row0038 : indexedFinalGate [3992, 4080, 4072, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0038
  have row0039 : indexedFinalGate [3992, 4080, 4072, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0039
  have row0040 : indexedFinalGate [3992, 4080, 4072, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0040
  have row0041 : indexedFinalGate [3992, 4080, 4072, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0041
  have row0042 : indexedFinalGate [3992, 4080, 4072, 768, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0042
  have row0043 : indexedFinalGate [3992, 4080, 4072, 2816, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0043
  have row0044 : indexedFinalGate [3992, 4080, 4072, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0044
  have row0045 : indexedFinalGate [3992, 4080, 4072, 2304, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0045
  have row0046 : indexedFinalGate [3992, 4080, 4072, 3328, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0046
  have row0047 : indexedFinalGate [3992, 4080, 4072, 3840, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0047
  have row0048 : indexedFinalGate [3992, 4080, 4072, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0048
  have row0049 : indexedFinalGate [3992, 4080, 4072, 3584, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0049
  have row0050 : indexedFinalGate [3992, 4080, 4072, 3840, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0050
  have row0051 : indexedFinalGate [3992, 4080, 4072, 896, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0051
  have row0052 : indexedFinalGate [3992, 4080, 4072, 2944, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0052
  have row0053 : indexedFinalGate [3992, 4080, 4072, 3968, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0053
  have row0054 : indexedFinalGate [3992, 4080, 4072, 384, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0054
  have row0055 : indexedFinalGate [3992, 4080, 4072, 2432, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0055
  have row0056 : indexedFinalGate [3992, 4080, 4072, 3456, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0056
  have row0057 : indexedFinalGate [3992, 4080, 4072, 2176, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0057
  have row0058 : indexedFinalGate [3992, 4080, 4072, 3200, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0058
  have row0059 : indexedFinalGate [3992, 4080, 4072, 3712, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0059
  have row0060 : indexedFinalGate [3992, 4080, 4072, 3072, 3968, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0060
  have row0061 : indexedFinalGate [4056, 4080, 4072, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0061
  simp only [residualRowsPart1Window9384, List.all_cons, List.all_nil,
    row0017, row0018, row0019, row0020, row0021, row0022, row0023, row0024, row0025, row0026, row0027, row0028, row0029, row0030, row0031, row0032, row0033, row0034, row0035, row0036, row0037, row0038, row0039, row0040, row0041, row0042, row0043, row0044, row0045, row0046, row0047, row0048, row0049, row0050, row0051, row0052, row0053, row0054, row0055, row0056, row0057, row0058, row0059, row0060, row0061, Bool.true_and]

#print axioms original_checked_part1_window_9384_9512

/-- The first 512 original rows of the second Fin34 partition. -/
theorem original_checked_part1_prefix_512 :
    (second.take 512).all coveredCached = true := by
  have through384 : (second.take 384).all coveredCached = true := by
    simpa only [show (256 + 128 : Nat) = 384 by rfl] using
      all_take_add second coveredCached (first := 256) (width := 128)
        original_checked_part1_prefix_256 original_checked_part1_window_9256_9384
  simpa only [show (384 + 128 : Nat) = 512 by rfl] using
    all_take_add second coveredCached (first := 384) (width := 128)
      through384 original_checked_part1_window_9384_9512

#print axioms original_checked_part1_prefix_512

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
