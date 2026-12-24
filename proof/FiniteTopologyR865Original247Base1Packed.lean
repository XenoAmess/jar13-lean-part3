module

public import FiniteTopologyR865OriginalNoBeat247PrunedTreeGlue
public import FiniteTopologyR865Original247Base1Pack00
public import FiniteTopologyR865Original247Base1Pack01
public import FiniteTopologyR865Original247Base1Pack02
public import FiniteTopologyR865Original247Base1Pack03
public import FiniteTopologyR865Original247Base1Pack04
public import FiniteTopologyR865Original247Base1Pack05
public import FiniteTopologyR865Original247Base1Pack06
public import FiniteTopologyR865Original247Base1Pack07
public import FiniteTopologyR865Original247Base1Pack08
public import FiniteTopologyR865Original247Base1Pack09
public import FiniteTopologyR865Original247Base1Pack10
public import FiniteTopologyR865Original247Base1Pack11
public import FiniteTopologyR865Original247Base1Pack12
public import FiniteTopologyR865Original247Base1Pack13
public import FiniteTopologyR865Original247Base1Pack14
public import FiniteTopologyR865Original247Base1Pack15
public import FiniteTopologyR865Original247Base1Pack16
public import FiniteTopologyR865Original247Base1Pack17
public import FiniteTopologyR865Original247Base1Pack18
public import FiniteTopologyR865Original247Base1Pack19
public import FiniteTopologyR865Original247Base1Pack20
public import FiniteTopologyR865Original247Base1Pack21
public import FiniteTopologyR865Original247Base1Pack22
public import FiniteTopologyR865Original247Base1Pack23
public import FiniteTopologyR865Original247Base1Pack24
public import FiniteTopologyR865Original247Base1Pack25
public import FiniteTopologyR865Original247Base1Pack26
public import FiniteTopologyR865Original247Base1Pack27
public import FiniteTopologyR865Original247Base1Pack28
public import FiniteTopologyR865Original247Base1Pack29
public import FiniteTopologyR865Original247Base1Pack30
public import FiniteTopologyR865Original247Base1Pack31
public import FiniteTopologyR865Original247Base1Pack32
public import FiniteTopologyR865Original247Base1Pack33
public import FiniteTopologyR865Original247Base1Pack34
public import FiniteTopologyR865Original247Base1Pack35
public import FiniteTopologyR865Original247Base1Pack36
public import FiniteTopologyR865Original247Base1Pack37
public import FiniteTopologyR865Original247Base1Pack38
public import FiniteTopologyR865Original247Base1Pack39
public import FiniteTopologyR865Original247Base1Pack40
public import FiniteTopologyR865Original247Base1Pack41
public import FiniteTopologyR865Original247Base1Pack42
public import FiniteTopologyR865Original247Base1Pack43
public import FiniteTopologyR865Original247Base1Pack44
public import FiniteTopologyR865Original247Base1Pack45
public import FiniteTopologyR865Original247Base1Pack46
public import FiniteTopologyR865Original247Base1Pack47
public import FiniteTopologyR865Original247Base1Pack48
public import FiniteTopologyR865Original247Base1Pack49
public import FiniteTopologyR865Original247Base1Pack50
public import FiniteTopologyR865Original247Base1Pack51
public import FiniteTopologyR865Original247Base1Pack52
public import FiniteTopologyR865Original247Base1Pack53
public import FiniteTopologyR865Original247Base1Pack54
public import FiniteTopologyR865Original247Base1Pack55
public import FiniteTopologyR865Original247Base1Pack56

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxRecDepth 24000
set_option maxHeartbeats 0

private theorem original247Base103_03_03_03_03 :
    noBeatDirectPruned 12 2 7 7 [] [] 2 [0, 0, 3, 3, 3, 15, 3, 3, 3, 3, 3] [3, 15, 23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact original247Base103_03_03_03_03_03
  · exact original247Base103_03_03_03_03_15
  · exact original247Base103_03_03_03_03_23
  · exact original247Base103_03_03_03_03_27
  · exact original247Base103_03_03_03_03_31
  · exact original247Base103_03_03_03_03_63

private theorem original247Base103_03_03_03 :
    noBeatDirectPruned 12 2 7 7 [] [] 3 [0, 0, 3, 3, 3, 15, 3, 3, 3, 3] [3, 15, 23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact original247Base103_03_03_03_03
  · exact original247Base103_03_03_03_15
  · exact original247Base103_03_03_03_23
  · exact original247Base103_03_03_03_27
  · exact original247Base103_03_03_03_31
  · exact original247Base103_03_03_03_63

private theorem original247Base103_03_03_15 :
    noBeatDirectPruned 12 2 7 7 [] [] 3 [0, 0, 3, 3, 3, 15, 3, 3, 3, 15] [15, 23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact original247Base103_03_03_15_15
  · exact original247Base103_03_03_15_23
  · exact original247Base103_03_03_15_27
  · exact original247Base103_03_03_15_31
  · exact original247Base103_03_03_15_63

private theorem original247Base103_03_03_23 :
    noBeatDirectPruned 12 2 7 7 [] [] 3 [0, 0, 3, 3, 3, 15, 3, 3, 3, 23] [23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base103_03_03_23_23
  · exact original247Base103_03_03_23_27
  · exact original247Base103_03_03_23_31
  · exact original247Base103_03_03_23_63

private theorem original247Base103_03_03 :
    noBeatDirectPruned 12 2 7 7 [] [] 4 [0, 0, 3, 3, 3, 15, 3, 3, 3] [3, 15, 23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact original247Base103_03_03_03
  · exact original247Base103_03_03_15
  · exact original247Base103_03_03_23
  · exact original247Base103_03_03_27
  · exact original247Base103_03_03_31
  · exact original247Base103_03_03_63

private theorem original247Base103_03_15_15 :
    noBeatDirectPruned 12 2 7 7 [] [] 3 [0, 0, 3, 3, 3, 15, 3, 3, 15, 15] [15, 23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact original247Base103_03_15_15_15
  · exact original247Base103_03_15_15_23
  · exact original247Base103_03_15_15_27
  · exact original247Base103_03_15_15_31
  · exact original247Base103_03_15_15_63

private theorem original247Base103_03_15_23 :
    noBeatDirectPruned 12 2 7 7 [] [] 3 [0, 0, 3, 3, 3, 15, 3, 3, 15, 23] [23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base103_03_15_23_23
  · exact original247Base103_03_15_23_27
  · exact original247Base103_03_15_23_31
  · exact original247Base103_03_15_23_63

private theorem original247Base103_03_15 :
    noBeatDirectPruned 12 2 7 7 [] [] 4 [0, 0, 3, 3, 3, 15, 3, 3, 15] [15, 23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact original247Base103_03_15_15
  · exact original247Base103_03_15_23
  · exact original247Base103_03_15_27
  · exact original247Base103_03_15_31
  · exact original247Base103_03_15_63

private theorem original247Base103_03_23_23 :
    noBeatDirectPruned 12 2 7 7 [] [] 3 [0, 0, 3, 3, 3, 15, 3, 3, 23, 23] [23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base103_03_23_23_23
  · exact original247Base103_03_23_23_27
  · exact original247Base103_03_23_23_31
  · exact original247Base103_03_23_23_63

private theorem original247Base103_03_23 :
    noBeatDirectPruned 12 2 7 7 [] [] 4 [0, 0, 3, 3, 3, 15, 3, 3, 23] [23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base103_03_23_23
  · exact original247Base103_03_23_27
  · exact original247Base103_03_23_31
  · exact original247Base103_03_23_63

private theorem original247Base103_03 :
    noBeatDirectPruned 12 2 7 7 [] [] 5 [0, 0, 3, 3, 3, 15, 3, 3] [3, 15, 23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact original247Base103_03_03
  · exact original247Base103_03_15
  · exact original247Base103_03_23
  · exact original247Base103_03_27
  · exact original247Base103_03_31
  · exact original247Base103_03_63

private theorem original247Base103_15_15_15 :
    noBeatDirectPruned 12 2 7 7 [] [] 3 [0, 0, 3, 3, 3, 15, 3, 15, 15, 15] [15, 23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact original247Base103_15_15_15_15
  · exact original247Base103_15_15_15_23
  · exact original247Base103_15_15_15_27
  · exact original247Base103_15_15_15_31
  · exact original247Base103_15_15_15_63

private theorem original247Base103_15_15_23 :
    noBeatDirectPruned 12 2 7 7 [] [] 3 [0, 0, 3, 3, 3, 15, 3, 15, 15, 23] [23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base103_15_15_23_23
  · exact original247Base103_15_15_23_27
  · exact original247Base103_15_15_23_31
  · exact original247Base103_15_15_23_63

private theorem original247Base103_15_15 :
    noBeatDirectPruned 12 2 7 7 [] [] 4 [0, 0, 3, 3, 3, 15, 3, 15, 15] [15, 23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact original247Base103_15_15_15
  · exact original247Base103_15_15_23
  · exact original247Base103_15_15_27
  · exact original247Base103_15_15_31
  · exact original247Base103_15_15_63

private theorem original247Base103_15_23_23 :
    noBeatDirectPruned 12 2 7 7 [] [] 3 [0, 0, 3, 3, 3, 15, 3, 15, 23, 23] [23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base103_15_23_23_23
  · exact original247Base103_15_23_23_27
  · exact original247Base103_15_23_23_31
  · exact original247Base103_15_23_23_63

private theorem original247Base103_15_23 :
    noBeatDirectPruned 12 2 7 7 [] [] 4 [0, 0, 3, 3, 3, 15, 3, 15, 23] [23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base103_15_23_23
  · exact original247Base103_15_23_27
  · exact original247Base103_15_23_31
  · exact original247Base103_15_23_63

private theorem original247Base103_15 :
    noBeatDirectPruned 12 2 7 7 [] [] 5 [0, 0, 3, 3, 3, 15, 3, 15] [15, 23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact original247Base103_15_15
  · exact original247Base103_15_23
  · exact original247Base103_15_27
  · exact original247Base103_15_31
  · exact original247Base103_15_63

private theorem original247Base103_23_23_23 :
    noBeatDirectPruned 12 2 7 7 [] [] 3 [0, 0, 3, 3, 3, 15, 3, 23, 23, 23] [23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base103_23_23_23_23
  · exact original247Base103_23_23_23_27
  · exact original247Base103_23_23_23_31
  · exact original247Base103_23_23_23_63

private theorem original247Base103_23_23 :
    noBeatDirectPruned 12 2 7 7 [] [] 4 [0, 0, 3, 3, 3, 15, 3, 23, 23] [23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base103_23_23_23
  · exact original247Base103_23_23_27
  · exact original247Base103_23_23_31
  · exact original247Base103_23_23_63

private theorem original247Base103_23 :
    noBeatDirectPruned 12 2 7 7 [] [] 5 [0, 0, 3, 3, 3, 15, 3, 23] [23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base103_23_23
  · exact original247Base103_23_27
  · exact original247Base103_23_31
  · exact original247Base103_23_63

private theorem original247Base103_27 :
    noBeatDirectPruned 12 2 7 7 [] [] 5 [0, 0, 3, 3, 3, 15, 3, 27] [27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact original247Base103_27_27
  · exact original247Base103_27_31
  · exact original247Base103_27_63

private theorem original247Base103 :
    noBeatDirectPruned 12 2 7 7 [] [] 6 [0, 0, 3, 3, 3, 15, 3] [3, 15, 23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact original247Base103_03
  · exact original247Base103_15
  · exact original247Base103_23
  · exact original247Base103_27
  · exact original247Base103_31
  · exact original247Base103_63

private theorem original247Base115_15_15_15 :
    noBeatDirectPruned 12 2 7 7 [] [] 3 [0, 0, 3, 3, 3, 15, 15, 15, 15, 15] [15, 23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact original247Base115_15_15_15_15
  · exact original247Base115_15_15_15_23
  · exact original247Base115_15_15_15_27
  · exact original247Base115_15_15_15_31
  · exact original247Base115_15_15_15_63

private theorem original247Base115_15_15_23 :
    noBeatDirectPruned 12 2 7 7 [] [] 3 [0, 0, 3, 3, 3, 15, 15, 15, 15, 23] [23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base115_15_15_23_23
  · exact original247Base115_15_15_23_27
  · exact original247Base115_15_15_23_31
  · exact original247Base115_15_15_23_63

private theorem original247Base115_15_15 :
    noBeatDirectPruned 12 2 7 7 [] [] 4 [0, 0, 3, 3, 3, 15, 15, 15, 15] [15, 23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact original247Base115_15_15_15
  · exact original247Base115_15_15_23
  · exact original247Base115_15_15_27
  · exact original247Base115_15_15_31
  · exact original247Base115_15_15_63

private theorem original247Base115_15_23_23 :
    noBeatDirectPruned 12 2 7 7 [] [] 3 [0, 0, 3, 3, 3, 15, 15, 15, 23, 23] [23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base115_15_23_23_23
  · exact original247Base115_15_23_23_27
  · exact original247Base115_15_23_23_31
  · exact original247Base115_15_23_23_63

private theorem original247Base115_15_23 :
    noBeatDirectPruned 12 2 7 7 [] [] 4 [0, 0, 3, 3, 3, 15, 15, 15, 23] [23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base115_15_23_23
  · exact original247Base115_15_23_27
  · exact original247Base115_15_23_31
  · exact original247Base115_15_23_63

private theorem original247Base115_15 :
    noBeatDirectPruned 12 2 7 7 [] [] 5 [0, 0, 3, 3, 3, 15, 15, 15] [15, 23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact original247Base115_15_15
  · exact original247Base115_15_23
  · exact original247Base115_15_27
  · exact original247Base115_15_31
  · exact original247Base115_15_63

private theorem original247Base115_23_23_23 :
    noBeatDirectPruned 12 2 7 7 [] [] 3 [0, 0, 3, 3, 3, 15, 15, 23, 23, 23] [23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base115_23_23_23_23
  · exact original247Base115_23_23_23_27
  · exact original247Base115_23_23_23_31
  · exact original247Base115_23_23_23_63

private theorem original247Base115_23_23 :
    noBeatDirectPruned 12 2 7 7 [] [] 4 [0, 0, 3, 3, 3, 15, 15, 23, 23] [23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base115_23_23_23
  · exact original247Base115_23_23_27
  · exact original247Base115_23_23_31
  · exact original247Base115_23_23_63

private theorem original247Base115_23 :
    noBeatDirectPruned 12 2 7 7 [] [] 5 [0, 0, 3, 3, 3, 15, 15, 23] [23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base115_23_23
  · exact original247Base115_23_27
  · exact original247Base115_23_31
  · exact original247Base115_23_63

private theorem original247Base115_27 :
    noBeatDirectPruned 12 2 7 7 [] [] 5 [0, 0, 3, 3, 3, 15, 15, 27] [27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact original247Base115_27_27
  · exact original247Base115_27_31
  · exact original247Base115_27_63

private theorem original247Base115 :
    noBeatDirectPruned 12 2 7 7 [] [] 6 [0, 0, 3, 3, 3, 15, 15] [15, 23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact original247Base115_15
  · exact original247Base115_23
  · exact original247Base115_27
  · exact original247Base115_31
  · exact original247Base115_63

private theorem original247Base123_23_23_23 :
    noBeatDirectPruned 12 2 7 7 [] [] 3 [0, 0, 3, 3, 3, 15, 23, 23, 23, 23] [23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base123_23_23_23_23
  · exact original247Base123_23_23_23_27
  · exact original247Base123_23_23_23_31
  · exact original247Base123_23_23_23_63

private theorem original247Base123_23_23 :
    noBeatDirectPruned 12 2 7 7 [] [] 4 [0, 0, 3, 3, 3, 15, 23, 23, 23] [23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base123_23_23_23
  · exact original247Base123_23_23_27
  · exact original247Base123_23_23_31
  · exact original247Base123_23_23_63

private theorem original247Base123_23 :
    noBeatDirectPruned 12 2 7 7 [] [] 5 [0, 0, 3, 3, 3, 15, 23, 23] [23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base123_23_23
  · exact original247Base123_23_27
  · exact original247Base123_23_31
  · exact original247Base123_23_63

private theorem original247Base123_27 :
    noBeatDirectPruned 12 2 7 7 [] [] 5 [0, 0, 3, 3, 3, 15, 23, 27] [27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact original247Base123_27_27
  · exact original247Base123_27_31
  · exact original247Base123_27_63

private theorem original247Base123 :
    noBeatDirectPruned 12 2 7 7 [] [] 6 [0, 0, 3, 3, 3, 15, 23] [23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base123_23
  · exact original247Base123_27
  · exact original247Base123_31
  · exact original247Base123_63

private theorem original247Base127_27 :
    noBeatDirectPruned 12 2 7 7 [] [] 5 [0, 0, 3, 3, 3, 15, 27, 27] [27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact original247Base127_27_27
  · exact original247Base127_27_31
  · exact original247Base127_27_63

private theorem original247Base127 :
    noBeatDirectPruned 12 2 7 7 [] [] 6 [0, 0, 3, 3, 3, 15, 27] [27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact original247Base127_27
  · exact original247Base127_31
  · exact original247Base127_63

private theorem original247Base1Root :
    noBeatDirectPruned 12 2 7 7 [] [] 7 [0, 0, 3, 3, 3, 15] [3, 15, 23, 27, 31, 63] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact original247Base103
  · exact original247Base115
  · exact original247Base123
  · exact original247Base127
  · exact original247Base131
  · exact original247Base163

theorem originalNoBeat247Base1_partitioned :
    R490FloorChecks.DirectPrefix.prefixCheckFast 12 2 7 7 [] [] [0, 0, 3, 3, 3, 15] = true := by
  apply R490FloorChecks.DirectPrefix.prefixCheckFast_of_pruned (by decide) (by decide)
  exact original247Base1Root

#print axioms originalNoBeat247Base1_partitioned

end FiniteTopology.WeakDeletionAddSixNoBeat
