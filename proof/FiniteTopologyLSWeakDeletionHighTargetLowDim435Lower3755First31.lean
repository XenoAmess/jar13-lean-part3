module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim435Lower3755Check
public import FiniteTopologyLSWeakDeletionSupportedUpperSingleton

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem first31Second31Third31 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [31, 31, 31]) [31, 31, 31] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [31, 31, 31]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first31Second31Third47 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [31, 31, 47]) [47, 31, 31] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [31, 31, 47]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first31Second31Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [31, 31, 55]) [55, 31, 31] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [31, 31, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first31Second31Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [31, 31, 63]) [63, 31, 31] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [31, 31, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first31Second31Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [31, 31, 127]) [127, 31, 31] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [31, 31, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first31Second31 :
    scanFilteredLast #[] 3 (lowDim435Lower3755After [31, 31]) [31, 31] lowDim435Lower3755Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3755After [31, 31] = [31, 47, 55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl
  · exact first31Second31Third31
  · exact first31Second31Third47
  · exact first31Second31Third55
  · exact first31Second31Third63
  · exact first31Second31Third127

private theorem first31Second47Third47 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [31, 47, 47]) [47, 47, 31] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [31, 47, 47]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first31Second47Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [31, 47, 55]) [55, 47, 31] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [31, 47, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first31Second47Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [31, 47, 63]) [63, 47, 31] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [31, 47, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first31Second47Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [31, 47, 127]) [127, 47, 31] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [31, 47, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first31Second47 :
    scanFilteredLast #[] 3 (lowDim435Lower3755After [31, 47]) [47, 31] lowDim435Lower3755Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3755After [31, 47] = [47, 55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · exact first31Second47Third47
  · exact first31Second47Third55
  · exact first31Second47Third63
  · exact first31Second47Third127

private theorem first31Second55Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [31, 55, 55]) [55, 55, 31] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [31, 55, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first31Second55Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [31, 55, 63]) [63, 55, 31] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [31, 55, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first31Second55Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [31, 55, 127]) [127, 55, 31] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [31, 55, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first31Second55 :
    scanFilteredLast #[] 3 (lowDim435Lower3755After [31, 55]) [55, 31] lowDim435Lower3755Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3755After [31, 55] = [55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact first31Second55Third55
  · exact first31Second55Third63
  · exact first31Second55Third127

private theorem first31Second63Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [31, 63, 63]) [63, 63, 31] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [31, 63, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first31Second63Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [31, 63, 127]) [127, 63, 31] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [31, 63, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first31Second63 :
    scanFilteredLast #[] 3 (lowDim435Lower3755After [31, 63]) [63, 31] lowDim435Lower3755Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3755After [31, 63] = [63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · exact first31Second63Third63
  · exact first31Second63Third127

private theorem first31Second127Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [31, 127, 127]) [127, 127, 31] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [31, 127, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first31Second127 :
    scanFilteredLast #[] 3 (lowDim435Lower3755After [31, 127]) [127, 31] lowDim435Lower3755Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3755After [31, 127] = [127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl
  · exact first31Second127Third127

theorem lowDim435Lower3755First31Certified :
    scanFilteredLast #[] 4 (lowDim435Lower3755After [31]) [31] lowDim435Lower3755Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro second listed
  have exactOpts : lowDim435Lower3755After [31] = [31, 47, 55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl
  · exact first31Second31
  · exact first31Second47
  · exact first31Second55
  · exact first31Second63
  · exact first31Second127

#print axioms lowDim435Lower3755First31Certified

end FiniteTopology.HighTarget
