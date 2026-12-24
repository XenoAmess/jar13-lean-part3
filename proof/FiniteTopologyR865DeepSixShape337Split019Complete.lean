module

public import FiniteTopologyR865DeepSixShape337Split019Columns
public import FiniteTopologyR865DeepSixShape337Split019Leaves000
public import FiniteTopologyR865DeepSixShape337Split019Leaves001
public import FiniteTopologyR865DeepSixShape337Split019Leaves002
public import FiniteTopologyR865DeepSixShape337Split019Leaves003
public import FiniteTopologyR865DeepSixShape337Split019Leaves004
public import FiniteTopologyR865DeepSixShape337Split019Leaves005
public import FiniteTopologyR865DeepSixShape337Split019Leaves006

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.Shape337

open WeakDeletionAddSixNoBeat

set_option maxRecDepth 60000
set_option maxHeartbeats 0

theorem checked_019_00_00_00 : subtreeCheck 19 [column019 0, column019 0, column019 0] 4 = true := by
  have choices : (originalLargeTopStateAfter 3 3 19 [column019 0, column019 0, column019 0]).available = [column019 0, column019 1, column019 2, column019 3, column019 4, column019 5, column019 6, column019 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 3), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_019_00_00_00_00, checked_019_00_00_00_01, checked_019_00_00_00_02, checked_019_00_00_00_03, checked_019_00_00_00_04, checked_019_00_00_00_05, checked_019_00_00_00_06, checked_019_00_00_00_07, Bool.true_and]

#print axioms checked_019_00_00_00

theorem checked_019_00_00 : subtreeCheck 19 [column019 0, column019 0] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 19 [column019 0, column019 0]).available = [column019 0, column019 1, column019 2, column019 3, column019 4, column019 5, column019 6, column019 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_019_00_00_00, checked_019_00_00_01, checked_019_00_00_02, checked_019_00_00_03, checked_019_00_00_04, checked_019_00_00_05, checked_019_00_00_06, checked_019_00_00_07, Bool.true_and]

#print axioms checked_019_00_00

theorem checked_019_00_01 : subtreeCheck 19 [column019 0, column019 1] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 19 [column019 0, column019 1]).available = [column019 1, column019 2, column019 3, column019 4, column019 5, column019 6, column019 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_019_00_01_01, checked_019_00_01_02, checked_019_00_01_03, checked_019_00_01_04, checked_019_00_01_05, checked_019_00_01_06, checked_019_00_01_07, Bool.true_and]

#print axioms checked_019_00_01

theorem checked_019_00_02 : subtreeCheck 19 [column019 0, column019 2] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 19 [column019 0, column019 2]).available = [column019 2, column019 3, column019 4, column019 5, column019 6, column019 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_019_00_02_02, checked_019_00_02_03, checked_019_00_02_04, checked_019_00_02_05, checked_019_00_02_06, checked_019_00_02_07, Bool.true_and]

#print axioms checked_019_00_02

theorem checked_019_00 : subtreeCheck 19 [column019 0] 6 = true := by
  have choices : (originalLargeTopStateAfter 3 3 19 [column019 0]).available = [column019 0, column019 1, column019 2, column019 3, column019 4, column019 5, column019 6, column019 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 5), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_019_00_00, checked_019_00_01, checked_019_00_02, checked_019_00_03, checked_019_00_04, checked_019_00_05, checked_019_00_06, checked_019_00_07, Bool.true_and]

#print axioms checked_019_00

theorem checked_019_01_01 : subtreeCheck 19 [column019 1, column019 1] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 19 [column019 1, column019 1]).available = [column019 1, column019 2, column019 3, column019 4, column019 5, column019 6, column019 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_019_01_01_01, checked_019_01_01_02, checked_019_01_01_03, checked_019_01_01_04, checked_019_01_01_05, checked_019_01_01_06, checked_019_01_01_07, Bool.true_and]

#print axioms checked_019_01_01

theorem checked_019_01_02 : subtreeCheck 19 [column019 1, column019 2] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 19 [column019 1, column019 2]).available = [column019 2, column019 3, column019 4, column019 5, column019 6, column019 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_019_01_02_02, checked_019_01_02_03, checked_019_01_02_04, checked_019_01_02_05, checked_019_01_02_06, checked_019_01_02_07, Bool.true_and]

#print axioms checked_019_01_02

theorem checked_019_01 : subtreeCheck 19 [column019 1] 6 = true := by
  have choices : (originalLargeTopStateAfter 3 3 19 [column019 1]).available = [column019 1, column019 2, column019 3, column019 4, column019 5, column019 6, column019 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 5), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_019_01_01, checked_019_01_02, checked_019_01_03, checked_019_01_04, checked_019_01_05, checked_019_01_06, checked_019_01_07, Bool.true_and]

#print axioms checked_019_01

theorem checked_019_02_02 : subtreeCheck 19 [column019 2, column019 2] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 19 [column019 2, column019 2]).available = [column019 2, column019 3, column019 4, column019 5, column019 6, column019 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_019_02_02_02, checked_019_02_02_03, checked_019_02_02_04, checked_019_02_02_05, checked_019_02_02_06, checked_019_02_02_07, Bool.true_and]

#print axioms checked_019_02_02

theorem checked_019_02 : subtreeCheck 19 [column019 2] 6 = true := by
  have choices : (originalLargeTopStateAfter 3 3 19 [column019 2]).available = [column019 2, column019 3, column019 4, column019 5, column019 6, column019 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 5), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_019_02_02, checked_019_02_03, checked_019_02_04, checked_019_02_05, checked_019_02_06, checked_019_02_07, Bool.true_and]

#print axioms checked_019_02

theorem checked_019_root : subtreeCheck 19 [] 7 = true := by
  have choices : (originalLargeTopStateAfter 3 3 19 []).available = [column019 0, column019 1, column019 2, column019 3, column019 4, column019 5, column019 6, column019 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 6), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_019_00, checked_019_01, checked_019_02, checked_019_03, checked_019_04, checked_019_05, checked_019_06, checked_019_07, Bool.true_and]

#print axioms checked_019_root

theorem checked_ordered_prefix_019 : checkOrderedPrefix 19 = true := by
  rw [checkOrderedPrefix_eq_subtree]
  exact checked_019_root

#print axioms checked_ordered_prefix_019

end FiniteTopology.R865DeepSixThreshold.Shape337
