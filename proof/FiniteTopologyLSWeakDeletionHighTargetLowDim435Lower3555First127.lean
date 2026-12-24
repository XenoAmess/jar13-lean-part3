module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim435Lower3555Check
public import FiniteTopologyLSWeakDeletionSupportedUpperSingleton

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem first127Second127Third127 :
    scanFilteredLast #[] 2 (lowDim435Lower3555After [127, 127, 127]) [127, 127, 127] lowDim435Lower3555Check = true := by
  refine scanFilteredLast_two_of_supported (width := 7) (earlier := [127, 127, 127]) ?_ ?_
  · exact scanSupportedUpperLastTwo_of_single_completion (cap := 127)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro d e sparse
    simp only [lowDim435Lower3555Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem first127Second127 :
    scanFilteredLast #[] 3 (lowDim435Lower3555After [127, 127]) [127, 127] lowDim435Lower3555Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c listed
  have exactOpts : lowDim435Lower3555After [127, 127] = [127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl
  · exact first127Second127Third127

theorem lowDim435Lower3555First127Certified :
    scanFilteredLast #[] 4 (lowDim435Lower3555After [127]) [127] lowDim435Lower3555Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro second listed
  have exactOpts : lowDim435Lower3555After [127] = [127] := by decide +kernel
  rw [exactOpts] at listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl
  · exact first127Second127

#print axioms lowDim435Lower3555First127Certified

end FiniteTopology.HighTarget
