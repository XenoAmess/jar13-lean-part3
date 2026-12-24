module

public import FiniteTopologyR865DeepSixShape337Split012Columns
public import FiniteTopologyR865DeepSixShape337Split012Leaves001
public import FiniteTopologyR865DeepSixShape337Split012Leaves002

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.Shape337

open WeakDeletionAddSixNoBeat

set_option maxRecDepth 60000
set_option maxHeartbeats 0

theorem checked_012_00_01 : subtreeCheck 12 [column012 0, column012 1] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 12 [column012 0, column012 1]).available = [column012 1, column012 2, column012 3, column012 4, column012 5, column012 6, column012 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_012_00_01_01, checked_012_00_01_02, checked_012_00_01_03, checked_012_00_01_04, checked_012_00_01_05, checked_012_00_01_06, checked_012_00_01_07, Bool.true_and]

#print axioms checked_012_00_01

end FiniteTopology.R865DeepSixThreshold.Shape337
