module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases08

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case080

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4, 11] [([0],11), ([1],4), ([1, 4],11), ([0, 1, 4, 11],0)],
  piece 12 [0, 1, 5, 11] [([0],11), ([1],5), ([1, 5],11), ([0, 1, 5, 11],0)],
  piece 12 [0, 1, 2, 6, 7, 11] [([0],11), ([1],7), ([1, 7],2), ([1, 2, 7],6), ([1, 2, 6, 7],11), ([0, 1, 2, 6, 7, 11],0)],
  piece 12 [0, 1, 2, 8, 11] [([0],11), ([1],8), ([2],8), ([1, 2, 8],11), ([0, 1, 2, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([1],3), ([2],10), ([1, 3],0), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C080.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C080.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case080

namespace Case081

private def charts : List CategoricalPiece := [
  piece 12 [0, 2, 4, 11] [([0],11), ([2],4), ([2, 4],11), ([0, 2, 4, 11],0)],
  piece 12 [0, 2, 5, 11] [([0],11), ([2],5), ([2, 5],11), ([0, 2, 5, 11],0)],
  piece 12 [0, 1, 2, 6, 7, 11] [([0],11), ([1],7), ([1, 7],2), ([1, 2, 7],6), ([1, 2, 6, 7],11), ([0, 1, 2, 6, 7, 11],0)],
  piece 12 [0, 1, 2, 8, 11] [([0],11), ([1],8), ([2],8), ([1, 2, 8],11), ([0, 1, 2, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([1],3), ([2],10), ([1, 3],0), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C081.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C081.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case081

namespace Case082

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 3, 6, 10] [([1],6), ([1, 6],0), ([0, 1, 6],3), ([0, 1, 3, 6],10), ([0, 1, 3, 6, 10],3), ([0, 1, 3, 6, 10],0)],
  piece 11 [0, 1, 2, 4, 7, 10] [([1],7), ([2],0), ([1, 7],0), ([0, 1, 2, 7],4), ([0, 1, 2, 4, 7],10), ([0, 1, 2, 4, 7, 10],3), ([0, 1, 2, 4, 7, 10],0)],
  piece 11 [0, 1, 2, 5, 8, 10] [([0],2), ([0, 2],8), ([0, 2, 8],1), ([0, 1, 2, 8],5), ([0, 1, 2, 5, 8],10), ([0, 1, 2, 5, 8, 10],3), ([0, 1, 2, 5, 8, 10],0)],
  piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C082.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C082.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [988, 992, 896, 0, 0, 0, 0, 0, 0, 0, 568] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case082

namespace Case083

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 3, 6, 10] [([0],6), ([0, 6],1), ([0, 1, 6],3), ([0, 1, 3, 6],10), ([0, 1, 3, 6, 10],9), ([0, 1, 3, 6, 10],0)],
  piece 11 [0, 1, 2, 4, 7, 10] [([0],2), ([0, 2],7), ([0, 2, 7],1), ([0, 1, 2, 7],4), ([0, 1, 2, 4, 7],10), ([0, 1, 2, 4, 7, 10],9), ([0, 1, 2, 4, 7, 10],0)],
  piece 11 [0, 1, 2, 5, 8, 10] [([0],2), ([0, 2],8), ([0, 2, 8],1), ([0, 1, 2, 8],5), ([0, 1, 2, 5, 8],10), ([0, 1, 2, 5, 8, 10],9), ([0, 1, 2, 5, 8, 10],0)],
  piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],9), ([0, 1, 2, 9, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C083.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C083.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [964, 1016, 896, 0, 0, 0, 0, 0, 0, 0, 568] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case083

namespace Case084

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4, 11] [([0],11), ([1],4), ([1, 4],11), ([0, 1, 4, 11],0)],
  piece 12 [0, 1, 2, 5, 6, 11] [([0],11), ([1],5), ([2],6), ([1, 5],11), ([2, 6],11), ([0, 1, 2, 5, 6, 11],0)],
  piece 12 [0, 1, 2, 7, 11] [([0],11), ([1],7), ([2],7), ([1, 2, 7],11), ([0, 1, 2, 7, 11],0)],
  piece 12 [0, 1, 2, 8, 11] [([0],11), ([1],8), ([2],8), ([1, 2, 8],11), ([0, 1, 2, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([1],3), ([2],10), ([1, 3],0), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C084.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C084.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case084

namespace Case085

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C085.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C085.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [964, 1016, 768, 0, 0, 0, 0, 0, 0, 0, 760] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [480, 508, 0, 0, 0, 0, 0, 0, 0, 380] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![2, 3, 4, 5, 6, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case085

namespace Case086

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4, 11] [([0],4), ([1],11), ([0, 4],11), ([0, 1, 4, 11],4), ([0, 1, 4, 11],0)],
  piece 12 [0, 1, 2, 5, 6, 11] [([1],11), ([2],6), ([2, 6],0), ([0, 2, 6],5), ([0, 2, 5, 6],11), ([0, 1, 2, 5, 6, 11],4), ([0, 1, 2, 5, 6, 11],0)],
  piece 12 [0, 1, 2, 7, 11] [([0],7), ([1],11), ([2],7), ([0, 2, 7],11), ([0, 1, 2, 7, 11],4), ([0, 1, 2, 7, 11],0)],
  piece 12 [0, 1, 2, 8, 11] [([0],8), ([1],11), ([2],8), ([0, 2, 8],11), ([0, 1, 2, 8, 11],4), ([0, 1, 2, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([0],3), ([2],10), ([0, 3],1), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],4), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C086.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C086.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case086

namespace Case087

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  piece 12 [0, 1, 2, 5, 6] [([1],5), ([2],6), ([1, 5],0), ([0, 1, 5],6), ([0, 1, 2, 5, 6],0)],
  piece 12 [0, 1, 2, 7] [([0],7), ([1],7), ([2],7), ([0, 1, 2, 7],0)],
  piece 12 [0, 1, 2, 8] [([0],8), ([1],8), ([2],8), ([0, 1, 2, 8],0)],
  piece 12 [0, 1, 2, 3, 9, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([9],11), ([0, 1, 2, 3, 9, 11],9), ([0, 1, 2, 3, 9, 11],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C087.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C087.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case087

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
