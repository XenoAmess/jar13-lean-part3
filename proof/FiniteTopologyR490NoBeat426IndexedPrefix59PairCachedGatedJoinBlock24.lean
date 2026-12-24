module

public import FiniteTopologyR490PairCoverLight
public import FiniteTopologyR490NoBeat426IndexedPrefix59PairCachedGatedArithmeticPackFrom191
public import FiniteTopologyR490NoBeat426IndexedPrefix59PairCachedGatedArithmeticPackFrom193
public import FiniteTopologyR490PairBank426At59
public import FiniteTopologyR490NoBeat426IndexedPrefix59PairCachedGatedJoinBlock23
public import FiniteTopologyR490NoBeat426IndexedPrefix59PairCachedGatedNumeric196
public import FiniteTopologyR490NoBeat426IndexedPrefix59PairCachedGatedJoinBlock2
public import FiniteTopologyR490NoBeat426IndexedPrefix59PairCachedGatedJoinBlock5
public import FiniteTopologyR490NoBeat426IndexedPrefix59PairCachedGatedJoinBlock7
public import FiniteTopologyR490NoBeat426IndexedPrefix59PairCachedGatedJoinBlock11
public import FiniteTopologyR490NoBeat426IndexedPrefix59PairCachedGatedJoinBlock13
public import FiniteTopologyR490NoBeat426IndexedPrefix59PairCachedGatedJoinBlock15
public import FiniteTopologyR490NoBeat426IndexedPrefix59PairCachedGatedJoinBlock17
public import FiniteTopologyR490NoBeat426IndexedPrefix59PairCachedGatedJoinBlock19
public import FiniteTopologyR490NoBeat426IndexedPrefix59PairCachedGatedJoinBlock21

@[expose] public section

namespace FiniteTopology.R490FloorChecks.Light

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem archive426PairCachedGated59After10Then12 :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 10] archive426PairCachedBank59 4 [15, 29] [(29, 20), (31, 22), (43, 33), (46, 36), (47, 37), (59, 48), (63, 52)] 31 15 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 10] archive426PairCachedBank59 3 [15, 29] [(29, 20), (31, 22), (43, 33), (46, 36), (47, 37), (59, 48), (63, 52)] 31 15 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated59After10Then12Then12
  · exact archive426PairCachedGated59After10Then12Then13
  · exact archive426PairCachedGated59After10Then12Then14
  · exact archive426PairCachedGated59After10Then12Then15
  · exact archive426PairCachedGated59After10Then12Then16
  · exact archive426PairCachedGated59After10Then12Then17
  · exact archive426PairCachedGated59After10Then12Then18

#print axioms archive426PairCachedGated59After10Then12

theorem archive426PairCachedGated59After10 :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 10] archive426PairCachedBank59 5 [15] [(15, 15), (27, 18), (29, 20), (31, 22), (43, 33), (46, 36), (47, 37), (59, 48), (63, 52)] 15 11 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 10] archive426PairCachedBank59 4 [15] [(15, 15), (27, 18), (29, 20), (31, 22), (43, 33), (46, 36), (47, 37), (59, 48), (63, 52)] 15 11 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated59After10Then10
  · exact archive426PairCachedGated59After10Then11
  · exact archive426PairCachedGated59After10Then12
  · exact archive426PairCachedGated59After10Then13
  · exact archive426PairCachedGated59After10Then14
  · exact archive426PairCachedGated59After10Then15
  · exact archive426PairCachedGated59After10Then16
  · exact archive426PairCachedGated59After10Then17
  · exact archive426PairCachedGated59After10Then18

#print axioms archive426PairCachedGated59After10

theorem archive426PairCachedGated59After11Then11 :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 10] archive426PairCachedBank59 4 [27, 27] [(27, 18), (29, 20), (31, 22), (43, 33), (46, 36), (47, 37), (59, 48), (63, 52)] 27 26 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 10] archive426PairCachedBank59 3 [27, 27] [(27, 18), (29, 20), (31, 22), (43, 33), (46, 36), (47, 37), (59, 48), (63, 52)] 27 26 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated59After11Then11Then11
  · exact archive426PairCachedGated59After11Then11Then12
  · exact archive426PairCachedGated59After11Then11Then13
  · exact archive426PairCachedGated59After11Then11Then14
  · exact archive426PairCachedGated59After11Then11Then15
  · exact archive426PairCachedGated59After11Then11Then16
  · exact archive426PairCachedGated59After11Then11Then17
  · exact archive426PairCachedGated59After11Then11Then18

#print axioms archive426PairCachedGated59After11Then11

theorem archive426PairCachedGated59After11 :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 10] archive426PairCachedBank59 5 [27] [(27, 18), (29, 20), (31, 22), (43, 33), (46, 36), (47, 37), (59, 48), (63, 52)] 27 10 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 10] archive426PairCachedBank59 4 [27] [(27, 18), (29, 20), (31, 22), (43, 33), (46, 36), (47, 37), (59, 48), (63, 52)] 27 10 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated59After11Then11
  · exact archive426PairCachedGated59After11Then12
  · exact archive426PairCachedGated59After11Then13
  · exact archive426PairCachedGated59After11Then14
  · exact archive426PairCachedGated59After11Then15
  · exact archive426PairCachedGated59After11Then16
  · exact archive426PairCachedGated59After11Then17
  · exact archive426PairCachedGated59After11Then18

#print axioms archive426PairCachedGated59After11

theorem archive426PairCachedGated59After12Then12 :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 10] archive426PairCachedBank59 4 [29, 29] [(29, 20), (31, 22), (43, 33), (46, 36), (47, 37), (59, 48), (63, 52)] 31 28 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 10] archive426PairCachedBank59 3 [29, 29] [(29, 20), (31, 22), (43, 33), (46, 36), (47, 37), (59, 48), (63, 52)] 31 28 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated59After12Then12Then12
  · exact archive426PairCachedGated59After12Then12Then13
  · exact archive426PairCachedGated59After12Then12Then14
  · exact archive426PairCachedGated59After12Then12Then15
  · exact archive426PairCachedGated59After12Then12Then16
  · exact archive426PairCachedGated59After12Then12Then17
  · exact archive426PairCachedGated59After12Then12Then18

#print axioms archive426PairCachedGated59After12Then12

theorem archive426PairCachedGated59After12Then13 :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 10] archive426PairCachedBank59 4 [29, 31] [(31, 22), (43, 33), (46, 36), (47, 37), (59, 48), (63, 52)] 31 30 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 10] archive426PairCachedBank59 3 [29, 31] [(31, 22), (43, 33), (46, 36), (47, 37), (59, 48), (63, 52)] 31 30 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated59After12Then13Then13
  · exact archive426PairCachedGated59After12Then13Then14
  · exact archive426PairCachedGated59After12Then13Then15
  · exact archive426PairCachedGated59After12Then13Then16
  · exact archive426PairCachedGated59After12Then13Then17
  · exact archive426PairCachedGated59After12Then13Then18

#print axioms archive426PairCachedGated59After12Then13

theorem archive426PairCachedGated59After12 :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 10] archive426PairCachedBank59 5 [29] [(29, 20), (31, 22), (43, 33), (46, 36), (47, 37), (59, 48), (63, 52)] 31 8 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 10] archive426PairCachedBank59 4 [29] [(29, 20), (31, 22), (43, 33), (46, 36), (47, 37), (59, 48), (63, 52)] 31 8 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated59After12Then12
  · exact archive426PairCachedGated59After12Then13
  · exact archive426PairCachedGated59After12Then14
  · exact archive426PairCachedGated59After12Then15
  · exact archive426PairCachedGated59After12Then16
  · exact archive426PairCachedGated59After12Then17
  · exact archive426PairCachedGated59After12Then18

#print axioms archive426PairCachedGated59After12

theorem archive426PairCachedGated59AfterRoot :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 10] archive426PairCachedBank59 6 [] [(3, 3), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (27, 18), (29, 20), (31, 22), (43, 33), (46, 36), (47, 37), (59, 48), (63, 52)] 11 8 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 10] archive426PairCachedBank59 5 [] [(3, 3), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (27, 18), (29, 20), (31, 22), (43, 33), (46, 36), (47, 37), (59, 48), (63, 52)] 11 8 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated59After0
  · exact archive426PairCachedGated59After1
  · exact archive426PairCachedGated59After2
  · exact archive426PairCachedGated59After3
  · exact archive426PairCachedGated59After4
  · exact archive426PairCachedGated59After5
  · exact archive426PairCachedGated59After6
  · exact archive426PairCachedGated59After7
  · exact archive426PairCachedGated59After8
  · exact archive426PairCachedGated59After9
  · exact archive426PairCachedGated59After10
  · exact archive426PairCachedGated59After11
  · exact archive426PairCachedGated59After12
  · exact archive426PairCachedGated59After13
  · exact archive426PairCachedGated59After14
  · exact archive426PairCachedGated59After15
  · exact archive426PairCachedGated59After16
  · exact archive426PairCachedGated59After17
  · exact archive426PairCachedGated59After18

#print axioms archive426PairCachedGated59AfterRoot

end FiniteTopology.R490FloorChecks.Light
