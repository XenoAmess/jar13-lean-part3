module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim435Lower3555Check
public import FiniteTopologyLSWeakDeletionSupportedUpperSingleton

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem first23Second23Third23 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 23, 23]) [23, 23, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 23, 23]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second23Third27 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 23, 27]) [27, 23, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 23, 27]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second23Third31 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 23, 31]) [31, 23, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 23, 31]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second23Third39 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 23, 39]) [39, 23, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 23, 39]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second23Third45 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 23, 45]) [45, 23, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 23, 45]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second23Third47 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 23, 47]) [47, 23, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 23, 47]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second23Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 23, 55]) [55, 23, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 23, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second23Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 23, 63]) [63, 23, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 23, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second23Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 23, 127]) [127, 23, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 23, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second23 :
    scanFilteredLast #[] 3 (lowDim435Lower3555After [23, 23]) [23, 23] lowDim435Lower3555Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3555After [23, 23] = [23, 27, 31, 39, 45, 47, 55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact first23Second23Third23
  · exact first23Second23Third27
  · exact first23Second23Third31
  · exact first23Second23Third39
  · exact first23Second23Third45
  · exact first23Second23Third47
  · exact first23Second23Third55
  · exact first23Second23Third63
  · exact first23Second23Third127

private theorem first23Second27Third27 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 27, 27]) [27, 27, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 27, 27]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second27Third31 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 27, 31]) [31, 27, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 27, 31]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second27Third39 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 27, 39]) [39, 27, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 27, 39]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second27Third45 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 27, 45]) [45, 27, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 27, 45]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second27Third47 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 27, 47]) [47, 27, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 27, 47]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second27Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 27, 55]) [55, 27, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 27, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second27Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 27, 63]) [63, 27, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 27, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second27Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 27, 127]) [127, 27, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 27, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second27 :
    scanFilteredLast #[] 3 (lowDim435Lower3555After [23, 27]) [27, 23] lowDim435Lower3555Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3555After [23, 27] = [27, 31, 39, 45, 47, 55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact first23Second27Third27
  · exact first23Second27Third31
  · exact first23Second27Third39
  · exact first23Second27Third45
  · exact first23Second27Third47
  · exact first23Second27Third55
  · exact first23Second27Third63
  · exact first23Second27Third127

private theorem first23Second31Third31 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 31, 31]) [31, 31, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 31, 31]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second31Third39 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 31, 39]) [39, 31, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 31, 39]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second31Third45 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 31, 45]) [45, 31, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 31, 45]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second31Third47 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 31, 47]) [47, 31, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 31, 47]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second31Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 31, 55]) [55, 31, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 31, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second31Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 31, 63]) [63, 31, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 31, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second31Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 31, 127]) [127, 31, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 31, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second31 :
    scanFilteredLast #[] 3 (lowDim435Lower3555After [23, 31]) [31, 23] lowDim435Lower3555Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3555After [23, 31] = [31, 39, 45, 47, 55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact first23Second31Third31
  · exact first23Second31Third39
  · exact first23Second31Third45
  · exact first23Second31Third47
  · exact first23Second31Third55
  · exact first23Second31Third63
  · exact first23Second31Third127

private theorem first23Second39Third39 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 39, 39]) [39, 39, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 39, 39]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second39Third45 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 39, 45]) [45, 39, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 39, 45]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second39Third47 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 39, 47]) [47, 39, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 39, 47]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second39Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 39, 55]) [55, 39, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 39, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second39Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 39, 63]) [63, 39, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 39, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second39Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 39, 127]) [127, 39, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 39, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second39 :
    scanFilteredLast #[] 3 (lowDim435Lower3555After [23, 39]) [39, 23] lowDim435Lower3555Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3555After [23, 39] = [39, 45, 47, 55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
  · exact first23Second39Third39
  · exact first23Second39Third45
  · exact first23Second39Third47
  · exact first23Second39Third55
  · exact first23Second39Third63
  · exact first23Second39Third127

private theorem first23Second45Third45 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 45, 45]) [45, 45, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 45, 45]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second45Third47 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 45, 47]) [47, 45, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 45, 47]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second45Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 45, 55]) [55, 45, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 45, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second45Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 45, 63]) [63, 45, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 45, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second45Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 45, 127]) [127, 45, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 45, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second45 :
    scanFilteredLast #[] 3 (lowDim435Lower3555After [23, 45]) [45, 23] lowDim435Lower3555Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3555After [23, 45] = [45, 47, 55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl
  · exact first23Second45Third45
  · exact first23Second45Third47
  · exact first23Second45Third55
  · exact first23Second45Third63
  · exact first23Second45Third127

private theorem first23Second47Third47 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 47, 47]) [47, 47, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 47, 47]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second47Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 47, 55]) [55, 47, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 47, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second47Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 47, 63]) [63, 47, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 47, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second47Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 47, 127]) [127, 47, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 47, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second47 :
    scanFilteredLast #[] 3 (lowDim435Lower3555After [23, 47]) [47, 23] lowDim435Lower3555Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3555After [23, 47] = [47, 55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · exact first23Second47Third47
  · exact first23Second47Third55
  · exact first23Second47Third63
  · exact first23Second47Third127

private theorem first23Second55Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 55, 55]) [55, 55, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 55, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second55Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 55, 63]) [63, 55, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 55, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second55Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 55, 127]) [127, 55, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 55, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second55 :
    scanFilteredLast #[] 3 (lowDim435Lower3555After [23, 55]) [55, 23] lowDim435Lower3555Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3555After [23, 55] = [55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact first23Second55Third55
  · exact first23Second55Third63
  · exact first23Second55Third127

private theorem first23Second63Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 63, 63]) [63, 63, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 63, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second63Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 63, 127]) [127, 63, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 63, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second63 :
    scanFilteredLast #[] 3 (lowDim435Lower3555After [23, 63]) [63, 23] lowDim435Lower3555Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3555After [23, 63] = [63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · exact first23Second63Third63
  · exact first23Second63Third127

private theorem first23Second127Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [23, 127, 127]) [127, 127, 23] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [23, 127, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first23Second127 :
    scanFilteredLast #[] 3 (lowDim435Lower3555After [23, 127]) [127, 23] lowDim435Lower3555Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3555After [23, 127] = [127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl
  · exact first23Second127Third127

theorem lowDim435Lower3555First23Certified :
    scanFilteredLast #[] 4 (lowDim435Lower3555After [23]) [23] lowDim435Lower3555Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro second listed
  have exactOpts : lowDim435Lower3555After [23] = [23, 27, 31, 39, 45, 47, 55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact first23Second23
  · exact first23Second27
  · exact first23Second31
  · exact first23Second39
  · exact first23Second45
  · exact first23Second47
  · exact first23Second55
  · exact first23Second63
  · exact first23Second127

#print axioms lowDim435Lower3555First23Certified

end FiniteTopology.HighTarget
