module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim435Lower3355Check
public import FiniteTopologyLSWeakDeletionSupportedUpperSingleton

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem first59Second59Third59 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [59, 59, 59]) [59, 59, 59] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [59, 59, 59]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first59Second59Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [59, 59, 63]) [63, 59, 59] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [59, 59, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first59Second59Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [59, 59, 127]) [127, 59, 59] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [59, 59, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first59Second59 :
    scanFilteredLast #[] 3 (lowDim435Lower3355After [59, 59]) [59, 59] lowDim435Lower3355Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3355After [59, 59] = [59, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact first59Second59Third59
  · exact first59Second59Third63
  · exact first59Second59Third127

private theorem first59Second63Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [59, 63, 63]) [63, 63, 59] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [59, 63, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first59Second63Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [59, 63, 127]) [127, 63, 59] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [59, 63, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first59Second63 :
    scanFilteredLast #[] 3 (lowDim435Lower3355After [59, 63]) [63, 59] lowDim435Lower3355Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3355After [59, 63] = [63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · exact first59Second63Third63
  · exact first59Second63Third127

private theorem first59Second127Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [59, 127, 127]) [127, 127, 59] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [59, 127, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first59Second127 :
    scanFilteredLast #[] 3 (lowDim435Lower3355After [59, 127]) [127, 59] lowDim435Lower3355Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3355After [59, 127] = [127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl
  · exact first59Second127Third127

theorem lowDim435Lower3355First59Certified :
    scanFilteredLast #[] 4 (lowDim435Lower3355After [59]) [59] lowDim435Lower3355Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro second listed
  have exactOpts : lowDim435Lower3355After [59] = [59, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact first59Second59
  · exact first59Second63
  · exact first59Second127

#print axioms lowDim435Lower3355First59Certified

end FiniteTopology.HighTarget
