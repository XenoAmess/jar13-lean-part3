module

public import FiniteTopologyR865DeepSixShape337Split053Columns
public import FiniteTopologyR865DeepSixShape337Split053Leaves000
public import FiniteTopologyR865DeepSixShape337Split053Leaves001
public import FiniteTopologyR865DeepSixShape337Split053Leaves002
public import FiniteTopologyR865DeepSixShape337Split053Leaves003
public import FiniteTopologyR865DeepSixShape337Split053Leaves004
public import FiniteTopologyR865DeepSixShape337Split053Leaves005
public import FiniteTopologyR865DeepSixShape337Split053Leaves006

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.Shape337

open WeakDeletionAddSixNoBeat

set_option maxRecDepth 60000
set_option maxHeartbeats 0

theorem checked_053_00_00_00 : subtreeCheck 53 [column053 0, column053 0, column053 0] 4 = true := by
  have choices : (originalLargeTopStateAfter 3 3 53 [column053 0, column053 0, column053 0]).available = [column053 0, column053 1, column053 2, column053 3, column053 4, column053 5, column053 6, column053 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 3), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_053_00_00_00_00, checked_053_00_00_00_01, checked_053_00_00_00_02, checked_053_00_00_00_03, checked_053_00_00_00_04, checked_053_00_00_00_05, checked_053_00_00_00_06, checked_053_00_00_00_07, Bool.true_and]

#print axioms checked_053_00_00_00

theorem checked_053_00_00 : subtreeCheck 53 [column053 0, column053 0] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 53 [column053 0, column053 0]).available = [column053 0, column053 1, column053 2, column053 3, column053 4, column053 5, column053 6, column053 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_053_00_00_00, checked_053_00_00_01, checked_053_00_00_02, checked_053_00_00_03, checked_053_00_00_04, checked_053_00_00_05, checked_053_00_00_06, checked_053_00_00_07, Bool.true_and]

#print axioms checked_053_00_00

theorem checked_053_00_01 : subtreeCheck 53 [column053 0, column053 1] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 53 [column053 0, column053 1]).available = [column053 1, column053 2, column053 3, column053 4, column053 5, column053 6, column053 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_053_00_01_01, checked_053_00_01_02, checked_053_00_01_03, checked_053_00_01_04, checked_053_00_01_05, checked_053_00_01_06, checked_053_00_01_07, Bool.true_and]

#print axioms checked_053_00_01

theorem checked_053_00_02 : subtreeCheck 53 [column053 0, column053 2] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 53 [column053 0, column053 2]).available = [column053 2, column053 3, column053 4, column053 5, column053 6, column053 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_053_00_02_02, checked_053_00_02_03, checked_053_00_02_04, checked_053_00_02_05, checked_053_00_02_06, checked_053_00_02_07, Bool.true_and]

#print axioms checked_053_00_02

theorem checked_053_00 : subtreeCheck 53 [column053 0] 6 = true := by
  have choices : (originalLargeTopStateAfter 3 3 53 [column053 0]).available = [column053 0, column053 1, column053 2, column053 3, column053 4, column053 5, column053 6, column053 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 5), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_053_00_00, checked_053_00_01, checked_053_00_02, checked_053_00_03, checked_053_00_04, checked_053_00_05, checked_053_00_06, checked_053_00_07, Bool.true_and]

#print axioms checked_053_00

theorem checked_053_01_01 : subtreeCheck 53 [column053 1, column053 1] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 53 [column053 1, column053 1]).available = [column053 1, column053 2, column053 3, column053 4, column053 5, column053 6, column053 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_053_01_01_01, checked_053_01_01_02, checked_053_01_01_03, checked_053_01_01_04, checked_053_01_01_05, checked_053_01_01_06, checked_053_01_01_07, Bool.true_and]

#print axioms checked_053_01_01

theorem checked_053_01_02 : subtreeCheck 53 [column053 1, column053 2] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 53 [column053 1, column053 2]).available = [column053 2, column053 3, column053 4, column053 5, column053 6, column053 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_053_01_02_02, checked_053_01_02_03, checked_053_01_02_04, checked_053_01_02_05, checked_053_01_02_06, checked_053_01_02_07, Bool.true_and]

#print axioms checked_053_01_02

theorem checked_053_01 : subtreeCheck 53 [column053 1] 6 = true := by
  have choices : (originalLargeTopStateAfter 3 3 53 [column053 1]).available = [column053 1, column053 2, column053 3, column053 4, column053 5, column053 6, column053 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 5), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_053_01_01, checked_053_01_02, checked_053_01_03, checked_053_01_04, checked_053_01_05, checked_053_01_06, checked_053_01_07, Bool.true_and]

#print axioms checked_053_01

theorem checked_053_02_02 : subtreeCheck 53 [column053 2, column053 2] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 53 [column053 2, column053 2]).available = [column053 2, column053 3, column053 4, column053 5, column053 6, column053 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_053_02_02_02, checked_053_02_02_03, checked_053_02_02_04, checked_053_02_02_05, checked_053_02_02_06, checked_053_02_02_07, Bool.true_and]

#print axioms checked_053_02_02

theorem checked_053_02 : subtreeCheck 53 [column053 2] 6 = true := by
  have choices : (originalLargeTopStateAfter 3 3 53 [column053 2]).available = [column053 2, column053 3, column053 4, column053 5, column053 6, column053 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 5), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_053_02_02, checked_053_02_03, checked_053_02_04, checked_053_02_05, checked_053_02_06, checked_053_02_07, Bool.true_and]

#print axioms checked_053_02

theorem checked_053_root : subtreeCheck 53 [] 7 = true := by
  have choices : (originalLargeTopStateAfter 3 3 53 []).available = [column053 0, column053 1, column053 2, column053 3, column053 4, column053 5, column053 6, column053 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 6), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_053_00, checked_053_01, checked_053_02, checked_053_03, checked_053_04, checked_053_05, checked_053_06, checked_053_07, Bool.true_and]

#print axioms checked_053_root

theorem checked_ordered_prefix_053 : checkOrderedPrefix 53 = true := by
  rw [checkOrderedPrefix_eq_subtree]
  exact checked_053_root

#print axioms checked_ordered_prefix_053

end FiniteTopology.R865DeepSixThreshold.Shape337
