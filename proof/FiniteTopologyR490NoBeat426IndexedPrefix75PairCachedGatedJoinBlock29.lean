module

public import FiniteTopologyR490PairCoverLight
public import FiniteTopologyR490NoBeat426IndexedPrefix75PairCachedGatedArithmeticPackFrom345
public import FiniteTopologyR490NoBeat426IndexedPrefix75PairCachedGatedArithmeticPackFrom348
public import FiniteTopologyR490PairBank426At75
public import FiniteTopologyR490NoBeat426IndexedPrefix75PairCachedGatedJoinBlock3
public import FiniteTopologyR490NoBeat426IndexedPrefix75PairCachedGatedJoinBlock6
public import FiniteTopologyR490NoBeat426IndexedPrefix75PairCachedGatedJoinBlock9
public import FiniteTopologyR490NoBeat426IndexedPrefix75PairCachedGatedJoinBlock12
public import FiniteTopologyR490NoBeat426IndexedPrefix75PairCachedGatedJoinBlock15
public import FiniteTopologyR490NoBeat426IndexedPrefix75PairCachedGatedJoinBlock18
public import FiniteTopologyR490NoBeat426IndexedPrefix75PairCachedGatedJoinBlock21
public import FiniteTopologyR490NoBeat426IndexedPrefix75PairCachedGatedJoinBlock23
public import FiniteTopologyR490NoBeat426IndexedPrefix75PairCachedGatedJoinBlock25
public import FiniteTopologyR490NoBeat426IndexedPrefix75PairCachedGatedJoinBlock27
public import FiniteTopologyR490NoBeat426IndexedPrefix75PairCachedGatedJoinBlock28

@[expose] public section

namespace FiniteTopology.R490FloorChecks.Light

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem archive426PairCachedGated75After13Then13 :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 10, 12] archive426PairCachedBank75 4 [31, 31] [(31, 21), (45, 33), (46, 34), (47, 35), (62, 48), (63, 49)] 31 29 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 10, 12] archive426PairCachedBank75 3 [31, 31] [(31, 21), (45, 33), (46, 34), (47, 35), (62, 48), (63, 49)] 31 29 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated75After13Then13Then13
  · exact archive426PairCachedGated75After13Then13Then14
  · exact archive426PairCachedGated75After13Then13Then15
  · exact archive426PairCachedGated75After13Then13Then16
  · exact archive426PairCachedGated75After13Then13Then17
  · exact archive426PairCachedGated75After13Then13Then18

#print axioms archive426PairCachedGated75After13Then13

theorem archive426PairCachedGated75After13 :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 10, 12] archive426PairCachedBank75 5 [31] [(31, 21), (45, 33), (46, 34), (47, 35), (62, 48), (63, 49)] 31 12 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 10, 12] archive426PairCachedBank75 4 [31] [(31, 21), (45, 33), (46, 34), (47, 35), (62, 48), (63, 49)] 31 12 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated75After13Then13
  · exact archive426PairCachedGated75After13Then14
  · exact archive426PairCachedGated75After13Then15
  · exact archive426PairCachedGated75After13Then16
  · exact archive426PairCachedGated75After13Then17
  · exact archive426PairCachedGated75After13Then18

#print axioms archive426PairCachedGated75After13

theorem archive426PairCachedGated75AfterRoot :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 10, 12] archive426PairCachedBank75 6 [] [(3, 3), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (27, 17), (30, 20), (31, 21), (45, 33), (46, 34), (47, 35), (62, 48), (63, 49)] 14 8 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 10, 12] archive426PairCachedBank75 5 [] [(3, 3), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (27, 17), (30, 20), (31, 21), (45, 33), (46, 34), (47, 35), (62, 48), (63, 49)] 14 8 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated75After0
  · exact archive426PairCachedGated75After1
  · exact archive426PairCachedGated75After2
  · exact archive426PairCachedGated75After3
  · exact archive426PairCachedGated75After4
  · exact archive426PairCachedGated75After5
  · exact archive426PairCachedGated75After6
  · exact archive426PairCachedGated75After7
  · exact archive426PairCachedGated75After8
  · exact archive426PairCachedGated75After9
  · exact archive426PairCachedGated75After10
  · exact archive426PairCachedGated75After11
  · exact archive426PairCachedGated75After12
  · exact archive426PairCachedGated75After13
  · exact archive426PairCachedGated75After14
  · exact archive426PairCachedGated75After15
  · exact archive426PairCachedGated75After16
  · exact archive426PairCachedGated75After17
  · exact archive426PairCachedGated75After18

#print axioms archive426PairCachedGated75AfterRoot

end FiniteTopology.R490FloorChecks.Light
