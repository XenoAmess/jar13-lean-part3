module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim435Lower3355Check
public import FiniteTopologyLSWeakDeletionSupportedUpperSingleton

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem first43Second43Third43 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 43, 43]) [43, 43, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 43, 43]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second43Third47 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 43, 47]) [47, 43, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 43, 47]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second43Third51 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 43, 51]) [51, 43, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 43, 51]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second43Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 43, 55]) [55, 43, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 43, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second43Third59 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 43, 59]) [59, 43, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 43, 59]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second43Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 43, 63]) [63, 43, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 43, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second43Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 43, 127]) [127, 43, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 43, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second43 :
    scanFilteredLast #[] 3 (lowDim435Lower3355After [43, 43]) [43, 43] lowDim435Lower3355Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3355After [43, 43] = [43, 47, 51, 55, 59, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact first43Second43Third43
  · exact first43Second43Third47
  · exact first43Second43Third51
  · exact first43Second43Third55
  · exact first43Second43Third59
  · exact first43Second43Third63
  · exact first43Second43Third127

private theorem first43Second47Third47 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 47, 47]) [47, 47, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 47, 47]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second47Third51 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 47, 51]) [51, 47, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 47, 51]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second47Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 47, 55]) [55, 47, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 47, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second47Third59 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 47, 59]) [59, 47, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 47, 59]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second47Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 47, 63]) [63, 47, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 47, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second47Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 47, 127]) [127, 47, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 47, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second47 :
    scanFilteredLast #[] 3 (lowDim435Lower3355After [43, 47]) [47, 43] lowDim435Lower3355Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3355After [43, 47] = [47, 51, 55, 59, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
  · exact first43Second47Third47
  · exact first43Second47Third51
  · exact first43Second47Third55
  · exact first43Second47Third59
  · exact first43Second47Third63
  · exact first43Second47Third127

private theorem first43Second51Third51 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 51, 51]) [51, 51, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 51, 51]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second51Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 51, 55]) [55, 51, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 51, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second51Third59 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 51, 59]) [59, 51, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 51, 59]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second51Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 51, 63]) [63, 51, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 51, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second51Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 51, 127]) [127, 51, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 51, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second51 :
    scanFilteredLast #[] 3 (lowDim435Lower3355After [43, 51]) [51, 43] lowDim435Lower3355Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3355After [43, 51] = [51, 55, 59, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl
  · exact first43Second51Third51
  · exact first43Second51Third55
  · exact first43Second51Third59
  · exact first43Second51Third63
  · exact first43Second51Third127

private theorem first43Second55Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 55, 55]) [55, 55, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 55, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second55Third59 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 55, 59]) [59, 55, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 55, 59]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second55Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 55, 63]) [63, 55, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 55, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second55Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 55, 127]) [127, 55, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 55, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second55 :
    scanFilteredLast #[] 3 (lowDim435Lower3355After [43, 55]) [55, 43] lowDim435Lower3355Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3355After [43, 55] = [55, 59, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · exact first43Second55Third55
  · exact first43Second55Third59
  · exact first43Second55Third63
  · exact first43Second55Third127

private theorem first43Second59Third59 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 59, 59]) [59, 59, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 59, 59]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second59Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 59, 63]) [63, 59, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 59, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second59Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 59, 127]) [127, 59, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 59, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second59 :
    scanFilteredLast #[] 3 (lowDim435Lower3355After [43, 59]) [59, 43] lowDim435Lower3355Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3355After [43, 59] = [59, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact first43Second59Third59
  · exact first43Second59Third63
  · exact first43Second59Third127

private theorem first43Second63Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 63, 63]) [63, 63, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 63, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second63Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 63, 127]) [127, 63, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 63, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second63 :
    scanFilteredLast #[] 3 (lowDim435Lower3355After [43, 63]) [63, 43] lowDim435Lower3355Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3355After [43, 63] = [63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · exact first43Second63Third63
  · exact first43Second63Third127

private theorem first43Second127Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3355After [43, 127, 127]) [127, 127, 43] lowDim435Lower3355Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [43, 127, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3355Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first43Second127 :
    scanFilteredLast #[] 3 (lowDim435Lower3355After [43, 127]) [127, 43] lowDim435Lower3355Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3355After [43, 127] = [127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl
  · exact first43Second127Third127

theorem lowDim435Lower3355First43Certified :
    scanFilteredLast #[] 4 (lowDim435Lower3355After [43]) [43] lowDim435Lower3355Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro second listed
  have exactOpts : lowDim435Lower3355After [43] = [43, 47, 51, 55, 59, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact first43Second43
  · exact first43Second47
  · exact first43Second51
  · exact first43Second55
  · exact first43Second59
  · exact first43Second63
  · exact first43Second127

#print axioms lowDim435Lower3355First43Certified

end FiniteTopology.HighTarget
