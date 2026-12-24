module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim435Lower3355Check
public import FiniteTopologyLSWeakDeletionSupportedUpperSingleton

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem first51Second51Third51 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [51, 51, 51]) [51, 51, 51] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [51, 51, 51]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first51Second51Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [51, 51, 55]) [55, 51, 51] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [51, 51, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first51Second51Third59 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [51, 51, 59]) [59, 51, 51] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [51, 51, 59]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first51Second51Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [51, 51, 63]) [63, 51, 51] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [51, 51, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first51Second51Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [51, 51, 127]) [127, 51, 51] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [51, 51, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first51Second51 :
    scanFilteredLast #[] 3 (lowDim435Lower3355After [51, 51]) [51, 51] lowDim435Lower3355Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3355After [51, 51] = [51, 55, 59, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl
  · exact first51Second51Third51
  · exact first51Second51Third55
  · exact first51Second51Third59
  · exact first51Second51Third63
  · exact first51Second51Third127

private theorem first51Second55Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [51, 55, 55]) [55, 55, 51] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [51, 55, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first51Second55Third59 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [51, 55, 59]) [59, 55, 51] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [51, 55, 59]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first51Second55Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [51, 55, 63]) [63, 55, 51] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [51, 55, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first51Second55Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [51, 55, 127]) [127, 55, 51] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [51, 55, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first51Second55 :
    scanFilteredLast #[] 3 (lowDim435Lower3355After [51, 55]) [55, 51] lowDim435Lower3355Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3355After [51, 55] = [55, 59, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · exact first51Second55Third55
  · exact first51Second55Third59
  · exact first51Second55Third63
  · exact first51Second55Third127

private theorem first51Second59Third59 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [51, 59, 59]) [59, 59, 51] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [51, 59, 59]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first51Second59Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [51, 59, 63]) [63, 59, 51] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [51, 59, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first51Second59Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [51, 59, 127]) [127, 59, 51] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [51, 59, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first51Second59 :
    scanFilteredLast #[] 3 (lowDim435Lower3355After [51, 59]) [59, 51] lowDim435Lower3355Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3355After [51, 59] = [59, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact first51Second59Third59
  · exact first51Second59Third63
  · exact first51Second59Third127

private theorem first51Second63Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [51, 63, 63]) [63, 63, 51] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [51, 63, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first51Second63Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [51, 63, 127]) [127, 63, 51] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [51, 63, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first51Second63 :
    scanFilteredLast #[] 3 (lowDim435Lower3355After [51, 63]) [63, 51] lowDim435Lower3355Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3355After [51, 63] = [63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · exact first51Second63Third63
  · exact first51Second63Third127

private theorem first51Second127Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [51, 127, 127]) [127, 127, 51] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [51, 127, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first51Second127 :
    scanFilteredLast #[] 3 (lowDim435Lower3355After [51, 127]) [127, 51] lowDim435Lower3355Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3355After [51, 127] = [127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl
  · exact first51Second127Third127

theorem lowDim435Lower3355First51Certified :
    scanFilteredLast #[] 4 (lowDim435Lower3355After [51]) [51] lowDim435Lower3355Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro second listed
  have exactOpts : lowDim435Lower3355After [51] = [51, 55, 59, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl
  · exact first51Second51
  · exact first51Second55
  · exact first51Second59
  · exact first51Second63
  · exact first51Second127

#print axioms lowDim435Lower3355First51Certified

end FiniteTopology.HighTarget
