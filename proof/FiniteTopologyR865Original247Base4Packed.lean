module

public import FiniteTopologyR865OriginalNoBeat247PrunedTreeGlue
public import FiniteTopologyR865Original247Base4Pack00
public import FiniteTopologyR865Original247Base4Pack01
public import FiniteTopologyR865Original247Base4Pack02
public import FiniteTopologyR865Original247Base4Pack03
public import FiniteTopologyR865Original247Base4Pack04
public import FiniteTopologyR865Original247Base4Pack05
public import FiniteTopologyR865Original247Base4Pack06
public import FiniteTopologyR865Original247Base4Pack07
public import FiniteTopologyR865Original247Base4Pack08
public import FiniteTopologyR865Original247Base4Pack09
public import FiniteTopologyR865Original247Base4Pack10
public import FiniteTopologyR865Original247Base4Pack11
public import FiniteTopologyR865Original247Base4Pack12
public import FiniteTopologyR865Original247Base4Pack13
public import FiniteTopologyR865Original247Base4Pack14
public import FiniteTopologyR865Original247Base4Pack15
public import FiniteTopologyR865Original247Base4Pack16
public import FiniteTopologyR865Original247Base4Pack17
public import FiniteTopologyR865Original247Base4Pack18
public import FiniteTopologyR865Original247Base4Pack19
public import FiniteTopologyR865Original247Base4Pack20
public import FiniteTopologyR865Original247Base4Pack21
public import FiniteTopologyR865Original247Base4Pack22
public import FiniteTopologyR865Original247Base4Pack23

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxRecDepth 24000
set_option maxHeartbeats 0

private theorem original247Base403_03_03_03 :
    noBeatDirectPruned 12 2 7 7 [] [] 3 [0, 0, 3, 3, 3, 31, 3, 3, 3, 3] [3, 15, 23, 27, 31] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact original247Base403_03_03_03_03
  · exact original247Base403_03_03_03_15
  · exact original247Base403_03_03_03_23
  · exact original247Base403_03_03_03_27
  · exact original247Base403_03_03_03_31

private theorem original247Base403_03_03_15 :
    noBeatDirectPruned 12 2 7 7 [] [] 3 [0, 0, 3, 3, 3, 31, 3, 3, 3, 15] [15, 23, 27, 31] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base403_03_03_15_15
  · exact original247Base403_03_03_15_23
  · exact original247Base403_03_03_15_27
  · exact original247Base403_03_03_15_31

private theorem original247Base403_03_03 :
    noBeatDirectPruned 12 2 7 7 [] [] 4 [0, 0, 3, 3, 3, 31, 3, 3, 3] [3, 15, 23, 27, 31] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact original247Base403_03_03_03
  · exact original247Base403_03_03_15
  · exact original247Base403_03_03_23
  · exact original247Base403_03_03_27
  · exact original247Base403_03_03_31

private theorem original247Base403_03_15_15 :
    noBeatDirectPruned 12 2 7 7 [] [] 3 [0, 0, 3, 3, 3, 31, 3, 3, 15, 15] [15, 23, 27, 31] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base403_03_15_15_15
  · exact original247Base403_03_15_15_23
  · exact original247Base403_03_15_15_27
  · exact original247Base403_03_15_15_31

private theorem original247Base403_03_15 :
    noBeatDirectPruned 12 2 7 7 [] [] 4 [0, 0, 3, 3, 3, 31, 3, 3, 15] [15, 23, 27, 31] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base403_03_15_15
  · exact original247Base403_03_15_23
  · exact original247Base403_03_15_27
  · exact original247Base403_03_15_31

private theorem original247Base403_03 :
    noBeatDirectPruned 12 2 7 7 [] [] 5 [0, 0, 3, 3, 3, 31, 3, 3] [3, 15, 23, 27, 31] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact original247Base403_03_03
  · exact original247Base403_03_15
  · exact original247Base403_03_23
  · exact original247Base403_03_27
  · exact original247Base403_03_31

private theorem original247Base403_15_15_15 :
    noBeatDirectPruned 12 2 7 7 [] [] 3 [0, 0, 3, 3, 3, 31, 3, 15, 15, 15] [15, 23, 27, 31] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base403_15_15_15_15
  · exact original247Base403_15_15_15_23
  · exact original247Base403_15_15_15_27
  · exact original247Base403_15_15_15_31

private theorem original247Base403_15_15 :
    noBeatDirectPruned 12 2 7 7 [] [] 4 [0, 0, 3, 3, 3, 31, 3, 15, 15] [15, 23, 27, 31] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base403_15_15_15
  · exact original247Base403_15_15_23
  · exact original247Base403_15_15_27
  · exact original247Base403_15_15_31

private theorem original247Base403_15 :
    noBeatDirectPruned 12 2 7 7 [] [] 5 [0, 0, 3, 3, 3, 31, 3, 15] [15, 23, 27, 31] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base403_15_15
  · exact original247Base403_15_23
  · exact original247Base403_15_27
  · exact original247Base403_15_31

private theorem original247Base403_23 :
    noBeatDirectPruned 12 2 7 7 [] [] 5 [0, 0, 3, 3, 3, 31, 3, 23] [23, 27, 31] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact original247Base403_23_23
  · exact original247Base403_23_27
  · exact original247Base403_23_31

private theorem original247Base403 :
    noBeatDirectPruned 12 2 7 7 [] [] 6 [0, 0, 3, 3, 3, 31, 3] [3, 15, 23, 27, 31] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact original247Base403_03
  · exact original247Base403_15
  · exact original247Base403_23
  · exact original247Base403_27
  · exact original247Base403_31

private theorem original247Base415_15_15_15 :
    noBeatDirectPruned 12 2 7 7 [] [] 3 [0, 0, 3, 3, 3, 31, 15, 15, 15, 15] [15, 23, 27, 31] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base415_15_15_15_15
  · exact original247Base415_15_15_15_23
  · exact original247Base415_15_15_15_27
  · exact original247Base415_15_15_15_31

private theorem original247Base415_15_15 :
    noBeatDirectPruned 12 2 7 7 [] [] 4 [0, 0, 3, 3, 3, 31, 15, 15, 15] [15, 23, 27, 31] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base415_15_15_15
  · exact original247Base415_15_15_23
  · exact original247Base415_15_15_27
  · exact original247Base415_15_15_31

private theorem original247Base415_15 :
    noBeatDirectPruned 12 2 7 7 [] [] 5 [0, 0, 3, 3, 3, 31, 15, 15] [15, 23, 27, 31] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base415_15_15
  · exact original247Base415_15_23
  · exact original247Base415_15_27
  · exact original247Base415_15_31

private theorem original247Base415_23 :
    noBeatDirectPruned 12 2 7 7 [] [] 5 [0, 0, 3, 3, 3, 31, 15, 23] [23, 27, 31] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact original247Base415_23_23
  · exact original247Base415_23_27
  · exact original247Base415_23_31

private theorem original247Base415 :
    noBeatDirectPruned 12 2 7 7 [] [] 6 [0, 0, 3, 3, 3, 31, 15] [15, 23, 27, 31] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact original247Base415_15
  · exact original247Base415_23
  · exact original247Base415_27
  · exact original247Base415_31

private theorem original247Base423_23 :
    noBeatDirectPruned 12 2 7 7 [] [] 5 [0, 0, 3, 3, 3, 31, 23, 23] [23, 27, 31] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact original247Base423_23_23
  · exact original247Base423_23_27
  · exact original247Base423_23_31

private theorem original247Base423 :
    noBeatDirectPruned 12 2 7 7 [] [] 6 [0, 0, 3, 3, 3, 31, 23] [23, 27, 31] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact original247Base423_23
  · exact original247Base423_27
  · exact original247Base423_31

private theorem original247Base4Root :
    noBeatDirectPruned 12 2 7 7 [] [] 7 [0, 0, 3, 3, 3, 31] [3, 15, 23, 27, 31] = true := by
  apply original247_pruned_step
  intro first member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact original247Base403
  · exact original247Base415
  · exact original247Base423
  · exact original247Base427
  · exact original247Base431

theorem originalNoBeat247Base4_partitioned :
    R490FloorChecks.DirectPrefix.prefixCheckFast 12 2 7 7 [] [] [0, 0, 3, 3, 3, 31] = true := by
  apply R490FloorChecks.DirectPrefix.prefixCheckFast_of_pruned (by decide) (by decide)
  exact original247Base4Root

#print axioms originalNoBeat247Base4_partitioned

end FiniteTopology.WeakDeletionAddSixNoBeat
