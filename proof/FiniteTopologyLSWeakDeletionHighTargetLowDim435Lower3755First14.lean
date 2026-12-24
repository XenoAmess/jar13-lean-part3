module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim435Lower3755Check
public import FiniteTopologyLSWeakDeletionSupportedUpperSingleton

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem first14Second14Third14 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 14, 14]) [14, 14, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 14, 14]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second14Third15 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 14, 15]) [15, 14, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 14, 15]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second14Third23 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 14, 23]) [23, 14, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 14, 23]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second14Third27 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 14, 27]) [27, 14, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 14, 27]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second14Third31 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 14, 31]) [31, 14, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 14, 31]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second14Third47 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 14, 47]) [47, 14, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 14, 47]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second14Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 14, 55]) [55, 14, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 14, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second14Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 14, 63]) [63, 14, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 14, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second14Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 14, 127]) [127, 14, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 14, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second14 :
    scanFilteredLast #[] 3 (lowDim435Lower3755After [14, 14]) [14, 14] lowDim435Lower3755Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3755After [14, 14] = [14, 15, 23, 27, 31, 47, 55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact first14Second14Third14
  · exact first14Second14Third15
  · exact first14Second14Third23
  · exact first14Second14Third27
  · exact first14Second14Third31
  · exact first14Second14Third47
  · exact first14Second14Third55
  · exact first14Second14Third63
  · exact first14Second14Third127

private theorem first14Second15Third15 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 15, 15]) [15, 15, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 15, 15]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second15Third23 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 15, 23]) [23, 15, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 15, 23]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second15Third27 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 15, 27]) [27, 15, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 15, 27]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second15Third31 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 15, 31]) [31, 15, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 15, 31]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second15Third47 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 15, 47]) [47, 15, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 15, 47]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second15Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 15, 55]) [55, 15, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 15, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second15Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 15, 63]) [63, 15, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 15, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second15Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 15, 127]) [127, 15, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 15, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second15 :
    scanFilteredLast #[] 3 (lowDim435Lower3755After [14, 15]) [15, 14] lowDim435Lower3755Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3755After [14, 15] = [15, 23, 27, 31, 47, 55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact first14Second15Third15
  · exact first14Second15Third23
  · exact first14Second15Third27
  · exact first14Second15Third31
  · exact first14Second15Third47
  · exact first14Second15Third55
  · exact first14Second15Third63
  · exact first14Second15Third127

private theorem first14Second23Third23 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 23, 23]) [23, 23, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 23, 23]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second23Third27 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 23, 27]) [27, 23, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 23, 27]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second23Third31 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 23, 31]) [31, 23, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 23, 31]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second23Third47 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 23, 47]) [47, 23, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 23, 47]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second23Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 23, 55]) [55, 23, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 23, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second23Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 23, 63]) [63, 23, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 23, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second23Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 23, 127]) [127, 23, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 23, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second23 :
    scanFilteredLast #[] 3 (lowDim435Lower3755After [14, 23]) [23, 14] lowDim435Lower3755Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3755After [14, 23] = [23, 27, 31, 47, 55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact first14Second23Third23
  · exact first14Second23Third27
  · exact first14Second23Third31
  · exact first14Second23Third47
  · exact first14Second23Third55
  · exact first14Second23Third63
  · exact first14Second23Third127

private theorem first14Second27Third27 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 27, 27]) [27, 27, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 27, 27]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second27Third31 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 27, 31]) [31, 27, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 27, 31]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second27Third47 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 27, 47]) [47, 27, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 27, 47]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second27Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 27, 55]) [55, 27, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 27, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second27Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 27, 63]) [63, 27, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 27, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second27Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 27, 127]) [127, 27, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 27, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second27 :
    scanFilteredLast #[] 3 (lowDim435Lower3755After [14, 27]) [27, 14] lowDim435Lower3755Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3755After [14, 27] = [27, 31, 47, 55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
  · exact first14Second27Third27
  · exact first14Second27Third31
  · exact first14Second27Third47
  · exact first14Second27Third55
  · exact first14Second27Third63
  · exact first14Second27Third127

private theorem first14Second31Third31 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 31, 31]) [31, 31, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 31, 31]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second31Third47 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 31, 47]) [47, 31, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 31, 47]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second31Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 31, 55]) [55, 31, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 31, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second31Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 31, 63]) [63, 31, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 31, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second31Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 31, 127]) [127, 31, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 31, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second31 :
    scanFilteredLast #[] 3 (lowDim435Lower3755After [14, 31]) [31, 14] lowDim435Lower3755Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3755After [14, 31] = [31, 47, 55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl
  · exact first14Second31Third31
  · exact first14Second31Third47
  · exact first14Second31Third55
  · exact first14Second31Third63
  · exact first14Second31Third127

private theorem first14Second47Third47 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 47, 47]) [47, 47, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 47, 47]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second47Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 47, 55]) [55, 47, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 47, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second47Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 47, 63]) [63, 47, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 47, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second47Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 47, 127]) [127, 47, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 47, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second47 :
    scanFilteredLast #[] 3 (lowDim435Lower3755After [14, 47]) [47, 14] lowDim435Lower3755Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3755After [14, 47] = [47, 55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · exact first14Second47Third47
  · exact first14Second47Third55
  · exact first14Second47Third63
  · exact first14Second47Third127

private theorem first14Second55Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 55, 55]) [55, 55, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 55, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second55Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 55, 63]) [63, 55, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 55, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second55Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 55, 127]) [127, 55, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 55, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second55 :
    scanFilteredLast #[] 3 (lowDim435Lower3755After [14, 55]) [55, 14] lowDim435Lower3755Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3755After [14, 55] = [55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact first14Second55Third55
  · exact first14Second55Third63
  · exact first14Second55Third127

private theorem first14Second63Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 63, 63]) [63, 63, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 63, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second63Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 63, 127]) [127, 63, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 63, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second63 :
    scanFilteredLast #[] 3 (lowDim435Lower3755After [14, 63]) [63, 14] lowDim435Lower3755Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3755After [14, 63] = [63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · exact first14Second63Third63
  · exact first14Second63Third127

private theorem first14Second127Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3755After [14, 127, 127]) [127, 127, 14] lowDim435Lower3755Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [14, 127, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3755Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first14Second127 :
    scanFilteredLast #[] 3 (lowDim435Lower3755After [14, 127]) [127, 14] lowDim435Lower3755Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3755After [14, 127] = [127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl
  · exact first14Second127Third127

theorem lowDim435Lower3755First14Certified :
    scanFilteredLast #[] 4 (lowDim435Lower3755After [14]) [14] lowDim435Lower3755Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro second listed
  have exactOpts : lowDim435Lower3755After [14] = [14, 15, 23, 27, 31, 47, 55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact first14Second14
  · exact first14Second15
  · exact first14Second23
  · exact first14Second27
  · exact first14Second31
  · exact first14Second47
  · exact first14Second55
  · exact first14Second63
  · exact first14Second127

#print axioms lowDim435Lower3755First14Certified

end FiniteTopology.HighTarget
