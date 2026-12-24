module

public import FiniteTopologyR490PairCoverLight
public import FiniteTopologyR490NoBeat426IndexedPrefix101PairCachedGatedArithmeticPackFrom422
public import FiniteTopologyR490PairBank426At101
public import FiniteTopologyR490NoBeat426IndexedPrefix101PairCachedGatedJoinBlock35
public import FiniteTopologyR490NoBeat426IndexedPrefix101PairCachedGatedArithmeticPackFrom424
public import FiniteTopologyR490NoBeat426IndexedPrefix101PairCachedGatedArithmeticPackFrom427
public import FiniteTopologyR490NoBeat426IndexedPrefix101PairCachedGatedJoinBlock4
public import FiniteTopologyR490NoBeat426IndexedPrefix101PairCachedGatedJoinBlock6
public import FiniteTopologyR490NoBeat426IndexedPrefix101PairCachedGatedJoinBlock7
public import FiniteTopologyR490NoBeat426IndexedPrefix101PairCachedGatedJoinBlock9
public import FiniteTopologyR490NoBeat426IndexedPrefix101PairCachedGatedJoinBlock13
public import FiniteTopologyR490NoBeat426IndexedPrefix101PairCachedGatedJoinBlock17
public import FiniteTopologyR490NoBeat426IndexedPrefix101PairCachedGatedJoinBlock22
public import FiniteTopologyR490NoBeat426IndexedPrefix101PairCachedGatedJoinBlock26
public import FiniteTopologyR490NoBeat426IndexedPrefix101PairCachedGatedJoinBlock29
public import FiniteTopologyR490NoBeat426IndexedPrefix101PairCachedGatedJoinBlock32
public import FiniteTopologyR490NoBeat426IndexedPrefix101PairCachedGatedJoinBlock34
public import FiniteTopologyR490NoBeat426IndexedPrefix101PairCachedGatedNumeric430

@[expose] public section

namespace FiniteTopology.R490FloorChecks.Light

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem archive426PairCachedGated101After12Then15 :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 12, 12] archive426PairCachedBank101 4 [30, 46] [(46, 34), (47, 35), (60, 48), (61, 49), (62, 50), (63, 51)] 62 14 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 12, 12] archive426PairCachedBank101 3 [30, 46] [(46, 34), (47, 35), (60, 48), (61, 49), (62, 50), (63, 51)] 62 14 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated101After12Then15Then15
  · exact archive426PairCachedGated101After12Then15Then16
  · exact archive426PairCachedGated101After12Then15Then17
  · exact archive426PairCachedGated101After12Then15Then18
  · exact archive426PairCachedGated101After12Then15Then19
  · exact archive426PairCachedGated101After12Then15Then20

#print axioms archive426PairCachedGated101After12Then15

theorem archive426PairCachedGated101After12 :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 12, 12] archive426PairCachedBank101 5 [30] [(30, 18), (31, 19), (45, 33), (46, 34), (47, 35), (60, 48), (61, 49), (62, 50), (63, 51)] 30 12 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 12, 12] archive426PairCachedBank101 4 [30] [(30, 18), (31, 19), (45, 33), (46, 34), (47, 35), (60, 48), (61, 49), (62, 50), (63, 51)] 30 12 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated101After12Then12
  · exact archive426PairCachedGated101After12Then13
  · exact archive426PairCachedGated101After12Then14
  · exact archive426PairCachedGated101After12Then15
  · exact archive426PairCachedGated101After12Then16
  · exact archive426PairCachedGated101After12Then17
  · exact archive426PairCachedGated101After12Then18
  · exact archive426PairCachedGated101After12Then19
  · exact archive426PairCachedGated101After12Then20

#print axioms archive426PairCachedGated101After12

theorem archive426PairCachedGated101After13Then13Then13 :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 12, 12] archive426PairCachedBank101 3 [31, 31, 31] [(31, 19), (45, 33), (46, 34), (47, 35), (60, 48), (61, 49), (62, 50), (63, 51)] 31 31 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 12, 12] archive426PairCachedBank101 2 [31, 31, 31] [(31, 19), (45, 33), (46, 34), (47, 35), (60, 48), (61, 49), (62, 50), (63, 51)] 31 31 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated101After13Then13Then13Then13
  · exact archive426PairCachedGated101After13Then13Then13Then14
  · exact archive426PairCachedGated101After13Then13Then13Then15
  · exact archive426PairCachedGated101After13Then13Then13Then16
  · exact archive426PairCachedGated101After13Then13Then13Then17
  · exact archive426PairCachedGated101After13Then13Then13Then18
  · exact archive426PairCachedGated101After13Then13Then13Then19
  · exact archive426PairCachedGated101After13Then13Then13Then20

#print axioms archive426PairCachedGated101After13Then13Then13

theorem archive426PairCachedGated101After13Then13 :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 12, 12] archive426PairCachedBank101 4 [31, 31] [(31, 19), (45, 33), (46, 34), (47, 35), (60, 48), (61, 49), (62, 50), (63, 51)] 31 31 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 12, 12] archive426PairCachedBank101 3 [31, 31] [(31, 19), (45, 33), (46, 34), (47, 35), (60, 48), (61, 49), (62, 50), (63, 51)] 31 31 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated101After13Then13Then13
  · exact archive426PairCachedGated101After13Then13Then14
  · exact archive426PairCachedGated101After13Then13Then15
  · exact archive426PairCachedGated101After13Then13Then16
  · exact archive426PairCachedGated101After13Then13Then17
  · exact archive426PairCachedGated101After13Then13Then18
  · exact archive426PairCachedGated101After13Then13Then19
  · exact archive426PairCachedGated101After13Then13Then20

#print axioms archive426PairCachedGated101After13Then13

theorem archive426PairCachedGated101After13Then14 :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 12, 12] archive426PairCachedBank101 4 [31, 45] [(45, 33), (46, 34), (47, 35), (60, 48), (61, 49), (62, 50), (63, 51)] 63 13 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 12, 12] archive426PairCachedBank101 3 [31, 45] [(45, 33), (46, 34), (47, 35), (60, 48), (61, 49), (62, 50), (63, 51)] 63 13 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated101After13Then14Then14
  · exact archive426PairCachedGated101After13Then14Then15
  · exact archive426PairCachedGated101After13Then14Then16
  · exact archive426PairCachedGated101After13Then14Then17
  · exact archive426PairCachedGated101After13Then14Then18
  · exact archive426PairCachedGated101After13Then14Then19
  · exact archive426PairCachedGated101After13Then14Then20

#print axioms archive426PairCachedGated101After13Then14

theorem archive426PairCachedGated101After13Then15 :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 12, 12] archive426PairCachedBank101 4 [31, 46] [(46, 34), (47, 35), (60, 48), (61, 49), (62, 50), (63, 51)] 63 14 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 12, 12] archive426PairCachedBank101 3 [31, 46] [(46, 34), (47, 35), (60, 48), (61, 49), (62, 50), (63, 51)] 63 14 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated101After13Then15Then15
  · exact archive426PairCachedGated101After13Then15Then16
  · exact archive426PairCachedGated101After13Then15Then17
  · exact archive426PairCachedGated101After13Then15Then18
  · exact archive426PairCachedGated101After13Then15Then19
  · exact archive426PairCachedGated101After13Then15Then20

#print axioms archive426PairCachedGated101After13Then15

theorem archive426PairCachedGated101After13 :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 12, 12] archive426PairCachedBank101 5 [31] [(31, 19), (45, 33), (46, 34), (47, 35), (60, 48), (61, 49), (62, 50), (63, 51)] 31 12 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 12, 12] archive426PairCachedBank101 4 [31] [(31, 19), (45, 33), (46, 34), (47, 35), (60, 48), (61, 49), (62, 50), (63, 51)] 31 12 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated101After13Then13
  · exact archive426PairCachedGated101After13Then14
  · exact archive426PairCachedGated101After13Then15
  · exact archive426PairCachedGated101After13Then16
  · exact archive426PairCachedGated101After13Then17
  · exact archive426PairCachedGated101After13Then18
  · exact archive426PairCachedGated101After13Then19
  · exact archive426PairCachedGated101After13Then20

#print axioms archive426PairCachedGated101After13

theorem archive426PairCachedGated101AfterRoot :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 12, 12] archive426PairCachedBank101 6 [] [(3, 3), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (29, 17), (30, 18), (31, 19), (45, 33), (46, 34), (47, 35), (60, 48), (61, 49), (62, 50), (63, 51)] 12 12 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 12, 12] archive426PairCachedBank101 5 [] [(3, 3), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (29, 17), (30, 18), (31, 19), (45, 33), (46, 34), (47, 35), (60, 48), (61, 49), (62, 50), (63, 51)] 12 12 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated101After0
  · exact archive426PairCachedGated101After1
  · exact archive426PairCachedGated101After2
  · exact archive426PairCachedGated101After3
  · exact archive426PairCachedGated101After4
  · exact archive426PairCachedGated101After5
  · exact archive426PairCachedGated101After6
  · exact archive426PairCachedGated101After7
  · exact archive426PairCachedGated101After8
  · exact archive426PairCachedGated101After9
  · exact archive426PairCachedGated101After10
  · exact archive426PairCachedGated101After11
  · exact archive426PairCachedGated101After12
  · exact archive426PairCachedGated101After13
  · exact archive426PairCachedGated101After14
  · exact archive426PairCachedGated101After15
  · exact archive426PairCachedGated101After16
  · exact archive426PairCachedGated101After17
  · exact archive426PairCachedGated101After18
  · exact archive426PairCachedGated101After19
  · exact archive426PairCachedGated101After20

#print axioms archive426PairCachedGated101AfterRoot

end FiniteTopology.R490FloorChecks.Light
