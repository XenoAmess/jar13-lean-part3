module

public import FiniteTopologyR490PairCoverLight
public import FiniteTopologyR490NoBeat426IndexedPrefix61PairCachedGatedJoinBlock23
public import FiniteTopologyR490NoBeat426IndexedPrefix61PairCachedGatedArithmeticPackFrom243
public import FiniteTopologyR490NoBeat426IndexedPrefix61PairCachedGatedArithmeticPackFrom246
public import FiniteTopologyR490PairBank426At61
public import FiniteTopologyR490NoBeat426IndexedPrefix61PairCachedGatedJoinBlock22
public import FiniteTopologyR490NoBeat426IndexedPrefix61PairCachedGatedArithmeticPackFrom249
public import FiniteTopologyR490NoBeat426IndexedPrefix61PairCachedGatedArithmeticPackFrom252
public import FiniteTopologyR490NoBeat426IndexedPrefix61PairCachedGatedArithmeticPackFrom255
public import FiniteTopologyR490NoBeat426IndexedPrefix61PairCachedGatedArithmeticPackFrom258

@[expose] public section

namespace FiniteTopology.R490FloorChecks.Light

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem archive426PairCachedGated61After8Then11 :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 12] archive426PairCachedBank61 4 [13, 27] [(27, 18), (29, 20), (31, 22), (45, 33), (46, 34), (47, 35), (61, 48), (63, 50)] 31 13 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 12] archive426PairCachedBank61 3 [13, 27] [(27, 18), (29, 20), (31, 22), (45, 33), (46, 34), (47, 35), (61, 48), (63, 50)] 31 13 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated61After8Then11Then11
  · exact archive426PairCachedGated61After8Then11Then12
  · exact archive426PairCachedGated61After8Then11Then13
  · exact archive426PairCachedGated61After8Then11Then14
  · exact archive426PairCachedGated61After8Then11Then15
  · exact archive426PairCachedGated61After8Then11Then16
  · exact archive426PairCachedGated61After8Then11Then17
  · exact archive426PairCachedGated61After8Then11Then18

#print axioms archive426PairCachedGated61After8Then11

theorem archive426PairCachedGated61After8Then12 :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 12] archive426PairCachedBank61 4 [13, 29] [(29, 20), (31, 22), (45, 33), (46, 34), (47, 35), (61, 48), (63, 50)] 29 13 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 12] archive426PairCachedBank61 3 [13, 29] [(29, 20), (31, 22), (45, 33), (46, 34), (47, 35), (61, 48), (63, 50)] 29 13 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated61After8Then12Then12
  · exact archive426PairCachedGated61After8Then12Then13
  · exact archive426PairCachedGated61After8Then12Then14
  · exact archive426PairCachedGated61After8Then12Then15
  · exact archive426PairCachedGated61After8Then12Then16
  · exact archive426PairCachedGated61After8Then12Then17
  · exact archive426PairCachedGated61After8Then12Then18

#print axioms archive426PairCachedGated61After8Then12

theorem archive426PairCachedGated61After8Then13 :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 12] archive426PairCachedBank61 4 [13, 31] [(31, 22), (45, 33), (46, 34), (47, 35), (61, 48), (63, 50)] 31 13 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 12] archive426PairCachedBank61 3 [13, 31] [(31, 22), (45, 33), (46, 34), (47, 35), (61, 48), (63, 50)] 31 13 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated61After8Then13Then13
  · exact archive426PairCachedGated61After8Then13Then14
  · exact archive426PairCachedGated61After8Then13Then15
  · exact archive426PairCachedGated61After8Then13Then16
  · exact archive426PairCachedGated61After8Then13Then17
  · exact archive426PairCachedGated61After8Then13Then18

#print axioms archive426PairCachedGated61After8Then13

theorem archive426PairCachedGated61After8 :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 12] archive426PairCachedBank61 5 [13] [(13, 13), (14, 14), (15, 15), (27, 18), (29, 20), (31, 22), (45, 33), (46, 34), (47, 35), (61, 48), (63, 50)] 13 13 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 12] archive426PairCachedBank61 4 [13] [(13, 13), (14, 14), (15, 15), (27, 18), (29, 20), (31, 22), (45, 33), (46, 34), (47, 35), (61, 48), (63, 50)] 13 13 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated61After8Then8
  · exact archive426PairCachedGated61After8Then9
  · exact archive426PairCachedGated61After8Then10
  · exact archive426PairCachedGated61After8Then11
  · exact archive426PairCachedGated61After8Then12
  · exact archive426PairCachedGated61After8Then13
  · exact archive426PairCachedGated61After8Then14
  · exact archive426PairCachedGated61After8Then15
  · exact archive426PairCachedGated61After8Then16
  · exact archive426PairCachedGated61After8Then17
  · exact archive426PairCachedGated61After8Then18

#print axioms archive426PairCachedGated61After8

theorem archive426PairCachedGated61After9Then9Then9 :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 12] archive426PairCachedBank61 3 [14, 14, 14] [(14, 14), (15, 15), (27, 18), (29, 20), (31, 22), (45, 33), (46, 34), (47, 35), (61, 48), (63, 50)] 15 14 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 12] archive426PairCachedBank61 2 [14, 14, 14] [(14, 14), (15, 15), (27, 18), (29, 20), (31, 22), (45, 33), (46, 34), (47, 35), (61, 48), (63, 50)] 15 14 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated61After9Then9Then9Then9
  · exact archive426PairCachedGated61After9Then9Then9Then10
  · exact archive426PairCachedGated61After9Then9Then9Then11
  · exact archive426PairCachedGated61After9Then9Then9Then12
  · exact archive426PairCachedGated61After9Then9Then9Then13
  · exact archive426PairCachedGated61After9Then9Then9Then14
  · exact archive426PairCachedGated61After9Then9Then9Then15
  · exact archive426PairCachedGated61After9Then9Then9Then16
  · exact archive426PairCachedGated61After9Then9Then9Then17
  · exact archive426PairCachedGated61After9Then9Then9Then18

#print axioms archive426PairCachedGated61After9Then9Then9

theorem archive426PairCachedGated61After9Then9Then10 :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 12] archive426PairCachedBank61 3 [14, 14, 15] [(15, 15), (27, 18), (29, 20), (31, 22), (45, 33), (46, 34), (47, 35), (61, 48), (63, 50)] 15 15 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 12] archive426PairCachedBank61 2 [14, 14, 15] [(15, 15), (27, 18), (29, 20), (31, 22), (45, 33), (46, 34), (47, 35), (61, 48), (63, 50)] 15 15 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated61After9Then9Then10Then10
  · exact archive426PairCachedGated61After9Then9Then10Then11
  · exact archive426PairCachedGated61After9Then9Then10Then12
  · exact archive426PairCachedGated61After9Then9Then10Then13
  · exact archive426PairCachedGated61After9Then9Then10Then14
  · exact archive426PairCachedGated61After9Then9Then10Then15
  · exact archive426PairCachedGated61After9Then9Then10Then16
  · exact archive426PairCachedGated61After9Then9Then10Then17
  · exact archive426PairCachedGated61After9Then9Then10Then18

#print axioms archive426PairCachedGated61After9Then9Then10

theorem archive426PairCachedGated61After9Then9Then11 :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 12] archive426PairCachedBank61 3 [14, 14, 27] [(27, 18), (29, 20), (31, 22), (45, 33), (46, 34), (47, 35), (61, 48), (63, 50)] 31 14 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 12] archive426PairCachedBank61 2 [14, 14, 27] [(27, 18), (29, 20), (31, 22), (45, 33), (46, 34), (47, 35), (61, 48), (63, 50)] 31 14 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated61After9Then9Then11Then11
  · exact archive426PairCachedGated61After9Then9Then11Then12
  · exact archive426PairCachedGated61After9Then9Then11Then13
  · exact archive426PairCachedGated61After9Then9Then11Then14
  · exact archive426PairCachedGated61After9Then9Then11Then15
  · exact archive426PairCachedGated61After9Then9Then11Then16
  · exact archive426PairCachedGated61After9Then9Then11Then17
  · exact archive426PairCachedGated61After9Then9Then11Then18

#print axioms archive426PairCachedGated61After9Then9Then11

theorem archive426PairCachedGated61After9Then9 :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 12] archive426PairCachedBank61 4 [14, 14] [(14, 14), (15, 15), (27, 18), (29, 20), (31, 22), (45, 33), (46, 34), (47, 35), (61, 48), (63, 50)] 15 14 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 12] archive426PairCachedBank61 3 [14, 14] [(14, 14), (15, 15), (27, 18), (29, 20), (31, 22), (45, 33), (46, 34), (47, 35), (61, 48), (63, 50)] 15 14 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated61After9Then9Then9
  · exact archive426PairCachedGated61After9Then9Then10
  · exact archive426PairCachedGated61After9Then9Then11
  · exact archive426PairCachedGated61After9Then9Then12
  · exact archive426PairCachedGated61After9Then9Then13
  · exact archive426PairCachedGated61After9Then9Then14
  · exact archive426PairCachedGated61After9Then9Then15
  · exact archive426PairCachedGated61After9Then9Then16
  · exact archive426PairCachedGated61After9Then9Then17
  · exact archive426PairCachedGated61After9Then9Then18

#print axioms archive426PairCachedGated61After9Then9

end FiniteTopology.R490FloorChecks.Light
