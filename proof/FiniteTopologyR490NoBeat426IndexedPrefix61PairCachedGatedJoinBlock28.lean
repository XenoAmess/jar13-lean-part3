module

public import FiniteTopologyR490PairCoverLight
public import FiniteTopologyR490NoBeat426IndexedPrefix61PairCachedGatedJoinBlock27
public import FiniteTopologyR490NoBeat426IndexedPrefix61PairCachedGatedArithmeticPackFrom294
public import FiniteTopologyR490PairBank426At61
public import FiniteTopologyR490NoBeat426IndexedPrefix61PairCachedGatedJoinBlock3
public import FiniteTopologyR490NoBeat426IndexedPrefix61PairCachedGatedJoinBlock5
public import FiniteTopologyR490NoBeat426IndexedPrefix61PairCachedGatedJoinBlock8
public import FiniteTopologyR490NoBeat426IndexedPrefix61PairCachedGatedJoinBlock12
public import FiniteTopologyR490NoBeat426IndexedPrefix61PairCachedGatedJoinBlock14
public import FiniteTopologyR490NoBeat426IndexedPrefix61PairCachedGatedJoinBlock17
public import FiniteTopologyR490NoBeat426IndexedPrefix61PairCachedGatedJoinBlock20
public import FiniteTopologyR490NoBeat426IndexedPrefix61PairCachedGatedJoinBlock22
public import FiniteTopologyR490NoBeat426IndexedPrefix61PairCachedGatedJoinBlock24
public import FiniteTopologyR490NoBeat426IndexedPrefix61PairCachedGatedJoinBlock25
public import FiniteTopologyR490NoBeat426IndexedPrefix61PairCachedGatedJoinBlock26

@[expose] public section

namespace FiniteTopology.R490FloorChecks.Light

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem archive426PairCachedGated61After13 :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 12] archive426PairCachedBank61 5 [31] [(31, 22), (45, 33), (46, 34), (47, 35), (61, 48), (63, 50)] 31 12 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 12] archive426PairCachedBank61 4 [31] [(31, 22), (45, 33), (46, 34), (47, 35), (61, 48), (63, 50)] 31 12 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated61After13Then13
  · exact archive426PairCachedGated61After13Then14
  · exact archive426PairCachedGated61After13Then15
  · exact archive426PairCachedGated61After13Then16
  · exact archive426PairCachedGated61After13Then17
  · exact archive426PairCachedGated61After13Then18

#print axioms archive426PairCachedGated61After13

theorem archive426PairCachedGated61AfterRoot :
    pairCachedCoverCheck 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 12] archive426PairCachedBank61 6 [] [(3, 3), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (27, 18), (29, 20), (31, 22), (45, 33), (46, 34), (47, 35), (61, 48), (63, 50)] 13 8 = true := by
  refine pairCachedCoverCheck_of_children 4 2 noBeat12LargeSourceIndex noBeat12LargeTargetIndex [0, 0, 0, 0, 9, 12] archive426PairCachedBank61 5 [] [(3, 3), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (27, 18), (29, 20), (31, 22), (45, 33), (46, 34), (47, 35), (61, 48), (63, 50)] 13 8 ?_
  apply List.all_eq_true.mpr
  intro column listed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact archive426PairCachedGated61After0
  · exact archive426PairCachedGated61After1
  · exact archive426PairCachedGated61After2
  · exact archive426PairCachedGated61After3
  · exact archive426PairCachedGated61After4
  · exact archive426PairCachedGated61After5
  · exact archive426PairCachedGated61After6
  · exact archive426PairCachedGated61After7
  · exact archive426PairCachedGated61After8
  · exact archive426PairCachedGated61After9
  · exact archive426PairCachedGated61After10
  · exact archive426PairCachedGated61After11
  · exact archive426PairCachedGated61After12
  · exact archive426PairCachedGated61After13
  · exact archive426PairCachedGated61After14
  · exact archive426PairCachedGated61After15
  · exact archive426PairCachedGated61After16
  · exact archive426PairCachedGated61After17
  · exact archive426PairCachedGated61After18

#print axioms archive426PairCachedGated61AfterRoot

end FiniteTopology.R490FloorChecks.Light
