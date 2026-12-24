module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim435Lower3555Check
public import FiniteTopologyLSWeakDeletionSupportedUpperSingleton

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem first39Second39Third39 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [39, 39, 39]) [39, 39, 39] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [39, 39, 39]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first39Second39Third45 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [39, 39, 45]) [45, 39, 39] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [39, 39, 45]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first39Second39Third47 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [39, 39, 47]) [47, 39, 39] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [39, 39, 47]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first39Second39Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [39, 39, 55]) [55, 39, 39] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [39, 39, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first39Second39Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [39, 39, 63]) [63, 39, 39] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [39, 39, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first39Second39Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [39, 39, 127]) [127, 39, 39] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [39, 39, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first39Second39 :
    scanFilteredLast #[] 3 (lowDim435Lower3555After [39, 39]) [39, 39] lowDim435Lower3555Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3555After [39, 39] = [39, 45, 47, 55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
  · exact first39Second39Third39
  · exact first39Second39Third45
  · exact first39Second39Third47
  · exact first39Second39Third55
  · exact first39Second39Third63
  · exact first39Second39Third127

private theorem first39Second45Third45 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [39, 45, 45]) [45, 45, 39] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [39, 45, 45]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first39Second45Third47 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [39, 45, 47]) [47, 45, 39] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [39, 45, 47]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first39Second45Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [39, 45, 55]) [55, 45, 39] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [39, 45, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first39Second45Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [39, 45, 63]) [63, 45, 39] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [39, 45, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first39Second45Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [39, 45, 127]) [127, 45, 39] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [39, 45, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first39Second45 :
    scanFilteredLast #[] 3 (lowDim435Lower3555After [39, 45]) [45, 39] lowDim435Lower3555Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3555After [39, 45] = [45, 47, 55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl
  · exact first39Second45Third45
  · exact first39Second45Third47
  · exact first39Second45Third55
  · exact first39Second45Third63
  · exact first39Second45Third127

private theorem first39Second47Third47 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [39, 47, 47]) [47, 47, 39] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [39, 47, 47]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first39Second47Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [39, 47, 55]) [55, 47, 39] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [39, 47, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first39Second47Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [39, 47, 63]) [63, 47, 39] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [39, 47, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first39Second47Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [39, 47, 127]) [127, 47, 39] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [39, 47, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first39Second47 :
    scanFilteredLast #[] 3 (lowDim435Lower3555After [39, 47]) [47, 39] lowDim435Lower3555Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3555After [39, 47] = [47, 55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · exact first39Second47Third47
  · exact first39Second47Third55
  · exact first39Second47Third63
  · exact first39Second47Third127

private theorem first39Second55Third55 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [39, 55, 55]) [55, 55, 39] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [39, 55, 55]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first39Second55Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [39, 55, 63]) [63, 55, 39] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [39, 55, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first39Second55Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [39, 55, 127]) [127, 55, 39] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [39, 55, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first39Second55 :
    scanFilteredLast #[] 3 (lowDim435Lower3555After [39, 55]) [55, 39] lowDim435Lower3555Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3555After [39, 55] = [55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact first39Second55Third55
  · exact first39Second55Third63
  · exact first39Second55Third127

private theorem first39Second63Third63 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [39, 63, 63]) [63, 63, 39] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [39, 63, 63]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first39Second63Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [39, 63, 127]) [127, 63, 39] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [39, 63, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first39Second63 :
    scanFilteredLast #[] 3 (lowDim435Lower3555After [39, 63]) [63, 39] lowDim435Lower3555Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3555After [39, 63] = [63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl
  · exact first39Second63Third63
  · exact first39Second63Third127

private theorem first39Second127Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [39, 127, 127]) [127, 127, 39] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [39, 127, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first39Second127 :
    scanFilteredLast #[] 3 (lowDim435Lower3555After [39, 127]) [127, 39] lowDim435Lower3555Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3555After [39, 127] = [127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl
  · exact first39Second127Third127

theorem lowDim435Lower3555First39Certified :
    scanFilteredLast #[] 4 (lowDim435Lower3555After [39]) [39] lowDim435Lower3555Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro second listed
  have exactOpts : lowDim435Lower3555After [39] = [39, 45, 47, 55, 63, 127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
  · exact first39Second39
  · exact first39Second45
  · exact first39Second47
  · exact first39Second55
  · exact first39Second63
  · exact first39Second127

#print axioms lowDim435Lower3555First39Certified

end FiniteTopology.HighTarget
