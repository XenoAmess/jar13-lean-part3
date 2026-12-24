module

public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Columns
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves000
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves001
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves002
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves003
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves004
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves005
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves006
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves007
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves008
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves009
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves010
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves011
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves012
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves013
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves014
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves015
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves016
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves017
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves018
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves019
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves020
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves021
public import FiniteTopologyR865DeepSixShape337SplitCalibrated004Leaves022

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.Shape337

open WeakDeletionAddSixNoBeat

set_option maxRecDepth 60000
set_option maxHeartbeats 0

theorem checked_004_00_00_00 : subtreeCheck 4 [column004 0, column004 0, column004 0] 4 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 [column004 0, column004 0, column004 0]).available = [column004 0, column004 1, column004 2, column004 3, column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 3), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_00_00_00_00, checked_004_00_00_00_01, checked_004_00_00_00_02, checked_004_00_00_00_03, checked_004_00_00_00_04, checked_004_00_00_00_05, checked_004_00_00_00_06, checked_004_00_00_00_07, checked_004_00_00_00_08, Bool.true_and]

#print axioms checked_004_00_00_00

theorem checked_004_00_00_01 : subtreeCheck 4 [column004 0, column004 0, column004 1] 4 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 [column004 0, column004 0, column004 1]).available = [column004 1, column004 2, column004 3, column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 3), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_00_00_01_01, checked_004_00_00_01_02, checked_004_00_00_01_03, checked_004_00_00_01_04, checked_004_00_00_01_05, checked_004_00_00_01_06, checked_004_00_00_01_07, checked_004_00_00_01_08, Bool.true_and]

#print axioms checked_004_00_00_01

theorem checked_004_00_00_02 : subtreeCheck 4 [column004 0, column004 0, column004 2] 4 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 [column004 0, column004 0, column004 2]).available = [column004 2, column004 3, column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 3), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_00_00_02_02, checked_004_00_00_02_03, checked_004_00_00_02_04, checked_004_00_00_02_05, checked_004_00_00_02_06, checked_004_00_00_02_07, checked_004_00_00_02_08, Bool.true_and]

#print axioms checked_004_00_00_02

theorem checked_004_00_00 : subtreeCheck 4 [column004 0, column004 0] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 [column004 0, column004 0]).available = [column004 0, column004 1, column004 2, column004 3, column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_00_00_00, checked_004_00_00_01, checked_004_00_00_02, checked_004_00_00_03, checked_004_00_00_04, checked_004_00_00_05, checked_004_00_00_06, checked_004_00_00_07, checked_004_00_00_08, Bool.true_and]

#print axioms checked_004_00_00

theorem checked_004_00_01_01 : subtreeCheck 4 [column004 0, column004 1, column004 1] 4 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 [column004 0, column004 1, column004 1]).available = [column004 1, column004 2, column004 3, column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 3), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_00_01_01_01, checked_004_00_01_01_02, checked_004_00_01_01_03, checked_004_00_01_01_04, checked_004_00_01_01_05, checked_004_00_01_01_06, checked_004_00_01_01_07, checked_004_00_01_01_08, Bool.true_and]

#print axioms checked_004_00_01_01

theorem checked_004_00_01_02 : subtreeCheck 4 [column004 0, column004 1, column004 2] 4 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 [column004 0, column004 1, column004 2]).available = [column004 2, column004 3, column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 3), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_00_01_02_02, checked_004_00_01_02_03, checked_004_00_01_02_04, checked_004_00_01_02_05, checked_004_00_01_02_06, checked_004_00_01_02_07, checked_004_00_01_02_08, Bool.true_and]

#print axioms checked_004_00_01_02

theorem checked_004_00_01 : subtreeCheck 4 [column004 0, column004 1] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 [column004 0, column004 1]).available = [column004 1, column004 2, column004 3, column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_00_01_01, checked_004_00_01_02, checked_004_00_01_03, checked_004_00_01_04, checked_004_00_01_05, checked_004_00_01_06, checked_004_00_01_07, checked_004_00_01_08, Bool.true_and]

#print axioms checked_004_00_01

theorem checked_004_00_02_02 : subtreeCheck 4 [column004 0, column004 2, column004 2] 4 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 [column004 0, column004 2, column004 2]).available = [column004 2, column004 3, column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 3), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_00_02_02_02, checked_004_00_02_02_03, checked_004_00_02_02_04, checked_004_00_02_02_05, checked_004_00_02_02_06, checked_004_00_02_02_07, checked_004_00_02_02_08, Bool.true_and]

#print axioms checked_004_00_02_02

theorem checked_004_00_02 : subtreeCheck 4 [column004 0, column004 2] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 [column004 0, column004 2]).available = [column004 2, column004 3, column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_00_02_02, checked_004_00_02_03, checked_004_00_02_04, checked_004_00_02_05, checked_004_00_02_06, checked_004_00_02_07, checked_004_00_02_08, Bool.true_and]

#print axioms checked_004_00_02

theorem checked_004_00_03 : subtreeCheck 4 [column004 0, column004 3] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 [column004 0, column004 3]).available = [column004 3, column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_00_03_03, checked_004_00_03_04, checked_004_00_03_05, checked_004_00_03_06, checked_004_00_03_07, checked_004_00_03_08, Bool.true_and]

#print axioms checked_004_00_03

theorem checked_004_00 : subtreeCheck 4 [column004 0] 6 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 [column004 0]).available = [column004 0, column004 1, column004 2, column004 3, column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 5), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_00_00, checked_004_00_01, checked_004_00_02, checked_004_00_03, checked_004_00_04, checked_004_00_05, checked_004_00_06, checked_004_00_07, checked_004_00_08, Bool.true_and]

#print axioms checked_004_00

theorem checked_004_01_01_01 : subtreeCheck 4 [column004 1, column004 1, column004 1] 4 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 [column004 1, column004 1, column004 1]).available = [column004 1, column004 2, column004 3, column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 3), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_01_01_01_01, checked_004_01_01_01_02, checked_004_01_01_01_03, checked_004_01_01_01_04, checked_004_01_01_01_05, checked_004_01_01_01_06, checked_004_01_01_01_07, checked_004_01_01_01_08, Bool.true_and]

#print axioms checked_004_01_01_01

theorem checked_004_01_01_02 : subtreeCheck 4 [column004 1, column004 1, column004 2] 4 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 [column004 1, column004 1, column004 2]).available = [column004 2, column004 3, column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 3), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_01_01_02_02, checked_004_01_01_02_03, checked_004_01_01_02_04, checked_004_01_01_02_05, checked_004_01_01_02_06, checked_004_01_01_02_07, checked_004_01_01_02_08, Bool.true_and]

#print axioms checked_004_01_01_02

theorem checked_004_01_01 : subtreeCheck 4 [column004 1, column004 1] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 [column004 1, column004 1]).available = [column004 1, column004 2, column004 3, column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_01_01_01, checked_004_01_01_02, checked_004_01_01_03, checked_004_01_01_04, checked_004_01_01_05, checked_004_01_01_06, checked_004_01_01_07, checked_004_01_01_08, Bool.true_and]

#print axioms checked_004_01_01

theorem checked_004_01_02_02 : subtreeCheck 4 [column004 1, column004 2, column004 2] 4 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 [column004 1, column004 2, column004 2]).available = [column004 2, column004 3, column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 3), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_01_02_02_02, checked_004_01_02_02_03, checked_004_01_02_02_04, checked_004_01_02_02_05, checked_004_01_02_02_06, checked_004_01_02_02_07, checked_004_01_02_02_08, Bool.true_and]

#print axioms checked_004_01_02_02

theorem checked_004_01_02 : subtreeCheck 4 [column004 1, column004 2] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 [column004 1, column004 2]).available = [column004 2, column004 3, column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_01_02_02, checked_004_01_02_03, checked_004_01_02_04, checked_004_01_02_05, checked_004_01_02_06, checked_004_01_02_07, checked_004_01_02_08, Bool.true_and]

#print axioms checked_004_01_02

theorem checked_004_01_03 : subtreeCheck 4 [column004 1, column004 3] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 [column004 1, column004 3]).available = [column004 3, column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_01_03_03, checked_004_01_03_04, checked_004_01_03_05, checked_004_01_03_06, checked_004_01_03_07, checked_004_01_03_08, Bool.true_and]

#print axioms checked_004_01_03

theorem checked_004_01 : subtreeCheck 4 [column004 1] 6 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 [column004 1]).available = [column004 1, column004 2, column004 3, column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 5), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_01_01, checked_004_01_02, checked_004_01_03, checked_004_01_04, checked_004_01_05, checked_004_01_06, checked_004_01_07, checked_004_01_08, Bool.true_and]

#print axioms checked_004_01

theorem checked_004_02_02_02 : subtreeCheck 4 [column004 2, column004 2, column004 2] 4 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 [column004 2, column004 2, column004 2]).available = [column004 2, column004 3, column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 3), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_02_02_02_02, checked_004_02_02_02_03, checked_004_02_02_02_04, checked_004_02_02_02_05, checked_004_02_02_02_06, checked_004_02_02_02_07, checked_004_02_02_02_08, Bool.true_and]

#print axioms checked_004_02_02_02

theorem checked_004_02_02 : subtreeCheck 4 [column004 2, column004 2] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 4 [column004 2, column004 2]).available = [column004 2, column004 3, column004 4, column004 5, column004 6, column004 7, column004 8] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_004_02_02_02, checked_004_02_02_03, checked_004_02_02_04, checked_004_02_02_05, checked_004_02_02_06, checked_004_02_02_07, checked_004_02_02_08, Bool.true_and]

#print axioms checked_004_02_02

end FiniteTopology.R865DeepSixThreshold.Shape337
