module

public import FiniteTopologyR865DeepSixShape337Split120Columns
public import FiniteTopologyR865DeepSixShape337Split120Leaves000
public import FiniteTopologyR865DeepSixShape337Split120Leaves001
public import FiniteTopologyR865DeepSixShape337Split120Leaves002
public import FiniteTopologyR865DeepSixShape337Split120Leaves003
public import FiniteTopologyR865DeepSixShape337Split120Leaves004
public import FiniteTopologyR865DeepSixShape337Split120Leaves005
public import FiniteTopologyR865DeepSixShape337Split120Leaves006

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.Shape337

open WeakDeletionAddSixNoBeat

set_option maxRecDepth 60000
set_option maxHeartbeats 0

theorem checked_120_00_00_00 : subtreeCheck 120 [column120 0, column120 0, column120 0] 4 = true := by
  have choices : (originalLargeTopStateAfter 3 3 120 [column120 0, column120 0, column120 0]).available = [column120 0, column120 1, column120 2, column120 3, column120 4, column120 5, column120 6, column120 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 3), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_120_00_00_00_00, checked_120_00_00_00_01, checked_120_00_00_00_02, checked_120_00_00_00_03, checked_120_00_00_00_04, checked_120_00_00_00_05, checked_120_00_00_00_06, checked_120_00_00_00_07, Bool.true_and]

#print axioms checked_120_00_00_00

theorem checked_120_00_00 : subtreeCheck 120 [column120 0, column120 0] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 120 [column120 0, column120 0]).available = [column120 0, column120 1, column120 2, column120 3, column120 4, column120 5, column120 6, column120 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_120_00_00_00, checked_120_00_00_01, checked_120_00_00_02, checked_120_00_00_03, checked_120_00_00_04, checked_120_00_00_05, checked_120_00_00_06, checked_120_00_00_07, Bool.true_and]

#print axioms checked_120_00_00

theorem checked_120_00_01 : subtreeCheck 120 [column120 0, column120 1] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 120 [column120 0, column120 1]).available = [column120 1, column120 2, column120 3, column120 4, column120 5, column120 6, column120 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_120_00_01_01, checked_120_00_01_02, checked_120_00_01_03, checked_120_00_01_04, checked_120_00_01_05, checked_120_00_01_06, checked_120_00_01_07, Bool.true_and]

#print axioms checked_120_00_01

theorem checked_120_00_02 : subtreeCheck 120 [column120 0, column120 2] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 120 [column120 0, column120 2]).available = [column120 2, column120 3, column120 4, column120 5, column120 6, column120 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_120_00_02_02, checked_120_00_02_03, checked_120_00_02_04, checked_120_00_02_05, checked_120_00_02_06, checked_120_00_02_07, Bool.true_and]

#print axioms checked_120_00_02

theorem checked_120_00 : subtreeCheck 120 [column120 0] 6 = true := by
  have choices : (originalLargeTopStateAfter 3 3 120 [column120 0]).available = [column120 0, column120 1, column120 2, column120 3, column120 4, column120 5, column120 6, column120 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 5), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_120_00_00, checked_120_00_01, checked_120_00_02, checked_120_00_03, checked_120_00_04, checked_120_00_05, checked_120_00_06, checked_120_00_07, Bool.true_and]

#print axioms checked_120_00

theorem checked_120_01_01 : subtreeCheck 120 [column120 1, column120 1] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 120 [column120 1, column120 1]).available = [column120 1, column120 2, column120 3, column120 4, column120 5, column120 6, column120 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_120_01_01_01, checked_120_01_01_02, checked_120_01_01_03, checked_120_01_01_04, checked_120_01_01_05, checked_120_01_01_06, checked_120_01_01_07, Bool.true_and]

#print axioms checked_120_01_01

theorem checked_120_01_02 : subtreeCheck 120 [column120 1, column120 2] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 120 [column120 1, column120 2]).available = [column120 2, column120 3, column120 4, column120 5, column120 6, column120 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_120_01_02_02, checked_120_01_02_03, checked_120_01_02_04, checked_120_01_02_05, checked_120_01_02_06, checked_120_01_02_07, Bool.true_and]

#print axioms checked_120_01_02

theorem checked_120_01 : subtreeCheck 120 [column120 1] 6 = true := by
  have choices : (originalLargeTopStateAfter 3 3 120 [column120 1]).available = [column120 1, column120 2, column120 3, column120 4, column120 5, column120 6, column120 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 5), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_120_01_01, checked_120_01_02, checked_120_01_03, checked_120_01_04, checked_120_01_05, checked_120_01_06, checked_120_01_07, Bool.true_and]

#print axioms checked_120_01

theorem checked_120_02_02 : subtreeCheck 120 [column120 2, column120 2] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 120 [column120 2, column120 2]).available = [column120 2, column120 3, column120 4, column120 5, column120 6, column120 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_120_02_02_02, checked_120_02_02_03, checked_120_02_02_04, checked_120_02_02_05, checked_120_02_02_06, checked_120_02_02_07, Bool.true_and]

#print axioms checked_120_02_02

theorem checked_120_02 : subtreeCheck 120 [column120 2] 6 = true := by
  have choices : (originalLargeTopStateAfter 3 3 120 [column120 2]).available = [column120 2, column120 3, column120 4, column120 5, column120 6, column120 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 5), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_120_02_02, checked_120_02_03, checked_120_02_04, checked_120_02_05, checked_120_02_06, checked_120_02_07, Bool.true_and]

#print axioms checked_120_02

theorem checked_120_root : subtreeCheck 120 [] 7 = true := by
  have choices : (originalLargeTopStateAfter 3 3 120 []).available = [column120 0, column120 1, column120 2, column120 3, column120 4, column120 5, column120 6, column120 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 6), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_120_00, checked_120_01, checked_120_02, checked_120_03, checked_120_04, checked_120_05, checked_120_06, checked_120_07, Bool.true_and]

#print axioms checked_120_root

theorem checked_ordered_prefix_120 : checkOrderedPrefix 120 = true := by
  rw [checkOrderedPrefix_eq_subtree]
  exact checked_120_root

#print axioms checked_ordered_prefix_120

end FiniteTopology.R865DeepSixThreshold.Shape337
