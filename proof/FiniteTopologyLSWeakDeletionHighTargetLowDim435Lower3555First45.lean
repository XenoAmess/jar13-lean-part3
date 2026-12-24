module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim435Lower3555Check
public import FiniteTopologyLSWeakDeletionSupportedUpperSingleton

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem first45Second45Third45 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [45, 45, 45]) [45, 45, 45] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [45, 45, 45]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first45Second45Third47 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [45, 45, 47]) [47, 45, 45] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [45, 45, 47]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first45Second45Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [45, 45, 55]) [55, 45, 45] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [45, 45, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first45Second45Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [45, 45, 63]) [63, 45, 45] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [45, 45, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first45Second45Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [45, 45, 127]) [127, 45, 45] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [45, 45, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first45Second45 :
    scanFilteredLast #[] 3 (lowDim435Lower3555After [45, 45]) [45, 45] lowDim435Lower3555Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3555After [45, 45] = [45, 47, 55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl
  · exact first45Second45Third45
  · exact first45Second45Third47
  · exact first45Second45Third55
  · exact first45Second45Third63
  · exact first45Second45Third127

private theorem first45Second47Third47 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [45, 47, 47]) [47, 47, 45] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [45, 47, 47]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first45Second47Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [45, 47, 55]) [55, 47, 45] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [45, 47, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first45Second47Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [45, 47, 63]) [63, 47, 45] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [45, 47, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first45Second47Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [45, 47, 127]) [127, 47, 45] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [45, 47, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first45Second47 :
    scanFilteredLast #[] 3 (lowDim435Lower3555After [45, 47]) [47, 45] lowDim435Lower3555Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3555After [45, 47] = [47, 55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · exact first45Second47Third47
  · exact first45Second47Third55
  · exact first45Second47Third63
  · exact first45Second47Third127

private theorem first45Second55Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [45, 55, 55]) [55, 55, 45] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [45, 55, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first45Second55Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [45, 55, 63]) [63, 55, 45] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [45, 55, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first45Second55Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [45, 55, 127]) [127, 55, 45] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [45, 55, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first45Second55 :
    scanFilteredLast #[] 3 (lowDim435Lower3555After [45, 55]) [55, 45] lowDim435Lower3555Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3555After [45, 55] = [55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact first45Second55Third55
  · exact first45Second55Third63
  · exact first45Second55Third127

private theorem first45Second63Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [45, 63, 63]) [63, 63, 45] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [45, 63, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first45Second63Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [45, 63, 127]) [127, 63, 45] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [45, 63, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first45Second63 :
    scanFilteredLast #[] 3 (lowDim435Lower3555After [45, 63]) [63, 45] lowDim435Lower3555Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3555After [45, 63] = [63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · exact first45Second63Third63
  · exact first45Second63Third127

private theorem first45Second127Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [45, 127, 127]) [127, 127, 45] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [45, 127, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first45Second127 :
    scanFilteredLast #[] 3 (lowDim435Lower3555After [45, 127]) [127, 45] lowDim435Lower3555Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3555After [45, 127] = [127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl
  · exact first45Second127Third127

theorem lowDim435Lower3555First45Certified :
    scanFilteredLast #[] 4 (lowDim435Lower3555After [45]) [45] lowDim435Lower3555Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro second listed
  have exactOpts : lowDim435Lower3555After [45] = [45, 47, 55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl
  · exact first45Second45
  · exact first45Second47
  · exact first45Second55
  · exact first45Second63
  · exact first45Second127

#print axioms lowDim435Lower3555First45Certified

end FiniteTopology.HighTarget
