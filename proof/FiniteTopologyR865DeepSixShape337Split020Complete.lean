module

public import FiniteTopologyR865DeepSixShape337Split020Columns
public import FiniteTopologyR865DeepSixShape337Split020Leaves000
public import FiniteTopologyR865DeepSixShape337Split020Leaves001
public import FiniteTopologyR865DeepSixShape337Split020Leaves002
public import FiniteTopologyR865DeepSixShape337Split020Leaves003
public import FiniteTopologyR865DeepSixShape337Split020Leaves004
public import FiniteTopologyR865DeepSixShape337Split020Leaves005
public import FiniteTopologyR865DeepSixShape337Split020Leaves006

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.Shape337

open WeakDeletionAddSixNoBeat

set_option maxRecDepth 60000
set_option maxHeartbeats 0

theorem checked_020_00_00_00 : subtreeCheck 20 [column020 0, column020 0, column020 0] 4 = true := by
  have choices : (originalLargeTopStateAfter 3 3 20 [column020 0, column020 0, column020 0]).available = [column020 0, column020 1, column020 2, column020 3, column020 4, column020 5, column020 6, column020 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 3), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_020_00_00_00_00, checked_020_00_00_00_01, checked_020_00_00_00_02, checked_020_00_00_00_03, checked_020_00_00_00_04, checked_020_00_00_00_05, checked_020_00_00_00_06, checked_020_00_00_00_07, Bool.true_and]

#print axioms checked_020_00_00_00

theorem checked_020_00_00 : subtreeCheck 20 [column020 0, column020 0] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 20 [column020 0, column020 0]).available = [column020 0, column020 1, column020 2, column020 3, column020 4, column020 5, column020 6, column020 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_020_00_00_00, checked_020_00_00_01, checked_020_00_00_02, checked_020_00_00_03, checked_020_00_00_04, checked_020_00_00_05, checked_020_00_00_06, checked_020_00_00_07, Bool.true_and]

#print axioms checked_020_00_00

theorem checked_020_00_01 : subtreeCheck 20 [column020 0, column020 1] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 20 [column020 0, column020 1]).available = [column020 1, column020 2, column020 3, column020 4, column020 5, column020 6, column020 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_020_00_01_01, checked_020_00_01_02, checked_020_00_01_03, checked_020_00_01_04, checked_020_00_01_05, checked_020_00_01_06, checked_020_00_01_07, Bool.true_and]

#print axioms checked_020_00_01

theorem checked_020_00_02 : subtreeCheck 20 [column020 0, column020 2] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 20 [column020 0, column020 2]).available = [column020 2, column020 3, column020 4, column020 5, column020 6, column020 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_020_00_02_02, checked_020_00_02_03, checked_020_00_02_04, checked_020_00_02_05, checked_020_00_02_06, checked_020_00_02_07, Bool.true_and]

#print axioms checked_020_00_02

theorem checked_020_00 : subtreeCheck 20 [column020 0] 6 = true := by
  have choices : (originalLargeTopStateAfter 3 3 20 [column020 0]).available = [column020 0, column020 1, column020 2, column020 3, column020 4, column020 5, column020 6, column020 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 5), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_020_00_00, checked_020_00_01, checked_020_00_02, checked_020_00_03, checked_020_00_04, checked_020_00_05, checked_020_00_06, checked_020_00_07, Bool.true_and]

#print axioms checked_020_00

theorem checked_020_01_01 : subtreeCheck 20 [column020 1, column020 1] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 20 [column020 1, column020 1]).available = [column020 1, column020 2, column020 3, column020 4, column020 5, column020 6, column020 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_020_01_01_01, checked_020_01_01_02, checked_020_01_01_03, checked_020_01_01_04, checked_020_01_01_05, checked_020_01_01_06, checked_020_01_01_07, Bool.true_and]

#print axioms checked_020_01_01

theorem checked_020_01_02 : subtreeCheck 20 [column020 1, column020 2] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 20 [column020 1, column020 2]).available = [column020 2, column020 3, column020 4, column020 5, column020 6, column020 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_020_01_02_02, checked_020_01_02_03, checked_020_01_02_04, checked_020_01_02_05, checked_020_01_02_06, checked_020_01_02_07, Bool.true_and]

#print axioms checked_020_01_02

theorem checked_020_01 : subtreeCheck 20 [column020 1] 6 = true := by
  have choices : (originalLargeTopStateAfter 3 3 20 [column020 1]).available = [column020 1, column020 2, column020 3, column020 4, column020 5, column020 6, column020 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 5), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_020_01_01, checked_020_01_02, checked_020_01_03, checked_020_01_04, checked_020_01_05, checked_020_01_06, checked_020_01_07, Bool.true_and]

#print axioms checked_020_01

theorem checked_020_02_02 : subtreeCheck 20 [column020 2, column020 2] 5 = true := by
  have choices : (originalLargeTopStateAfter 3 3 20 [column020 2, column020 2]).available = [column020 2, column020 3, column020 4, column020 5, column020 6, column020 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 4), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_020_02_02_02, checked_020_02_02_03, checked_020_02_02_04, checked_020_02_02_05, checked_020_02_02_06, checked_020_02_02_07, Bool.true_and]

#print axioms checked_020_02_02

theorem checked_020_02 : subtreeCheck 20 [column020 2] 6 = true := by
  have choices : (originalLargeTopStateAfter 3 3 20 [column020 2]).available = [column020 2, column020 3, column020 4, column020 5, column020 6, column020 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 5), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_020_02_02, checked_020_02_03, checked_020_02_04, checked_020_02_05, checked_020_02_06, checked_020_02_07, Bool.true_and]

#print axioms checked_020_02

theorem checked_020_root : subtreeCheck 20 [] 7 = true := by
  have choices : (originalLargeTopStateAfter 3 3 20 []).available = [column020 0, column020 1, column020 2, column020 3, column020 4, column020 5, column020 6, column020 7] := by
    decide +kernel
  rw [subtreeCheck_step (by decide : 0 < 6), choices]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append,
     checked_020_00, checked_020_01, checked_020_02, checked_020_03, checked_020_04, checked_020_05, checked_020_06, checked_020_07, Bool.true_and]

#print axioms checked_020_root

theorem checked_ordered_prefix_020 : checkOrderedPrefix 20 = true := by
  rw [checkOrderedPrefix_eq_subtree]
  exact checked_020_root

#print axioms checked_ordered_prefix_020

end FiniteTopology.R865DeepSixThreshold.Shape337
