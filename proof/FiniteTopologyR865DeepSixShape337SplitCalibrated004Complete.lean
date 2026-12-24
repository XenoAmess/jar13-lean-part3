module

public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Columns
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves022
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves023
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Nodes000
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves024
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves025
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves026
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves027

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.Shape337

open WeakDeletionAddSixNoBeat

set_option maxRecDepth 60000
set_option maxHeartbeats 0

theorem checked_004_02_03 : subtreeCheck 4 [column004 2, column004 3] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 [column004 2, column004 3]).available = [column004 3, column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_02_03_03, checked_004_02_03_04, checked_004_02_03_05, checked_004_02_03_06, checked_004_02_03_07, checked_004_02_03_08, Bool.true_and]

#print axioms checked_004_02_03

theorem checked_004_02 : subtreeCheck 4 [column004 2] 6 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 [column004 2]).available = [column004 2, column004 3, column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 5), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_02_02, checked_004_02_03, checked_004_02_04, checked_004_02_05, checked_004_02_06, checked_004_02_07, checked_004_02_08, Bool.true_and]

#print axioms checked_004_02

theorem checked_004_03_03 : subtreeCheck 4 [column004 3, column004 3] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 [column004 3, column004 3]).available = [column004 3, column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_03_03_03, checked_004_03_03_04, checked_004_03_03_05, checked_004_03_03_06, checked_004_03_03_07, checked_004_03_03_08, Bool.true_and]

#print axioms checked_004_03_03

theorem checked_004_03 : subtreeCheck 4 [column004 3] 6 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 [column004 3]).available = [column004 3, column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 5), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_03_03, checked_004_03_04, checked_004_03_05, checked_004_03_06, checked_004_03_07, checked_004_03_08, Bool.true_and]

#print axioms checked_004_03

theorem checked_004_04 : subtreeCheck 4 [column004 4] 6 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 [column004 4]).available = [column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 5), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_04_04, checked_004_04_05, checked_004_04_06, checked_004_04_07, checked_004_04_08, Bool.true_and]

#print axioms checked_004_04

theorem checked_004_root : subtreeCheck 4 [] 7 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 []).available = [column004 0, column004 1, column004 2, column004 3, column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 6), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_00, checked_004_01, checked_004_02, checked_004_03, checked_004_04, checked_004_05, checked_004_06, checked_004_07, checked_004_08, Bool.true_and]

#print axioms checked_004_root

theorem checked_ordered_prefix_004 : checkOrderedPrefix 4 = true := by
  rw [checkOrderedPrefix_eq_subtree]
  exact checked_004_root

#print axioms checked_ordered_prefix_004

end FiniteTopology.R865DeepSixThreshold.Shape337
