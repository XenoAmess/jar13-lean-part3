module

public import FiniteTopologyR865DeepSixShape337Split007Columns
public import FiniteTopologyR865DeepSixShape337Split007Leaves007
public import FiniteTopologyR865DeepSixShape337Split007Leaves008
public import FiniteTopologyR865DeepSixShape337Split007Leaves009

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.Shape337

open WeakDeletionAddSixNoBeat

set_option maxRecDepth 60000
set_option maxHeartbeats 0

theorem checked_007_00_02 : subtreeCheck 7 [column007 0, column007 2] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 7 [column007 0, column007 2]).available = [column007 2, column007 3, column007 4, column007 5, column007 6, column007 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_007_00_02_02, checked_007_00_02_03, checked_007_00_02_04, checked_007_00_02_05, checked_007_00_02_06, checked_007_00_02_07, Bool.true_and]

#print axioms checked_007_00_02

end FiniteTopology.R865DeepSixThreshold.Shape337
