module

public import FiniteTopologyR865DeepSixShape337Split007Columns
public import FiniteTopologyR865DeepSixShape337Split007Node000
public import FiniteTopologyR865DeepSixShape337Split007Leaves002
public import FiniteTopologyR865DeepSixShape337Split007Leaves003
public import FiniteTopologyR865DeepSixShape337Split007Leaves004

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.Shape337

open WeakDeletionAddSixNoBeat

set_option maxRecDepth 60000
set_option maxHeartbeats 0

theorem checked_007_00_00 : subtreeCheck 7 [column007 0, column007 0] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 7 [column007 0, column007 0]).available = [column007 0, column007 1, column007 2, column007 3, column007 4, column007 5, column007 6, column007 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_007_00_00_00, checked_007_00_00_01, checked_007_00_00_02, checked_007_00_00_03, checked_007_00_00_04, checked_007_00_00_05, checked_007_00_00_06, checked_007_00_00_07, Bool.true_and]

#print axioms checked_007_00_00

end FiniteTopology.R865DeepSixThreshold.Shape337
