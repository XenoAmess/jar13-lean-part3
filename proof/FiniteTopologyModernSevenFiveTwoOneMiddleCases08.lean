module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases06
public import FiniteTopologyModernSevenSingleMiddleCases07

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case064

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  piece 12 [0, 1, 5] [([0],5), ([1],5), ([0, 1, 5],0)],
  piece 12 [0, 1, 2, 6, 7] [([0],6), ([1],7), ([0, 6],2), ([0, 2, 6],7), ([0, 1, 2, 6, 7],1), ([0, 1, 2, 6, 7],3), ([0, 1, 2, 6, 7],0)],
  piece 12 [0, 1, 2, 8] [([0],8), ([1],8), ([2],8), ([0, 1, 2, 8],0)],
  piece 12 [0, 1, 2, 3, 9, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([9],11), ([0, 1, 2, 3, 9, 11],9), ([0, 1, 2, 3, 9, 11],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C064.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C064.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case064

namespace Case065

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 2, 4, 5] [([1],4), ([2],5), ([1, 4],0), ([0, 1, 4],5), ([0, 1, 2, 4, 5],0)],
  piece 12 [0, 2, 6] [([0],6), ([2],6), ([0, 2, 6],0)],
  piece 12 [0, 2, 7] [([0],7), ([2],7), ([0, 2, 7],0)],
  piece 12 [0, 1, 2, 8] [([0],8), ([1],8), ([2],8), ([0, 1, 2, 8],0)],
  piece 12 [0, 1, 2, 3, 9, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([9],11), ([0, 1, 2, 3, 9, 11],9), ([0, 1, 2, 3, 9, 11],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C065.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C065.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case065

namespace Case066

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  piece 12 [0, 2, 5] [([0],5), ([2],5), ([0, 2, 5],0)],
  piece 12 [0, 1, 2, 6, 7] [([0],6), ([1],7), ([0, 6],2), ([0, 2, 6],7), ([0, 1, 2, 6, 7],1), ([0, 1, 2, 6, 7],3), ([0, 1, 2, 6, 7],0)],
  piece 12 [0, 1, 2, 8] [([0],8), ([1],8), ([2],8), ([0, 1, 2, 8],0)],
  piece 12 [0, 1, 2, 3, 9, 11] [([1],3), ([2],11), ([1, 3],0), ([0, 1, 3],11), ([9],11), ([0, 1, 2, 3, 9, 11],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C066.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C066.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case066

namespace Case067

private def charts : List CategoricalPiece := [
  piece 12 [0, 2, 4] [([0],4), ([2],4), ([0, 2, 4],0)],
  piece 12 [0, 2, 5] [([0],5), ([2],5), ([0, 2, 5],0)],
  piece 12 [0, 1, 2, 6, 7] [([0],6), ([1],7), ([0, 6],2), ([0, 2, 6],7), ([0, 1, 2, 6, 7],1), ([0, 1, 2, 6, 7],3), ([0, 1, 2, 6, 7],0)],
  piece 12 [0, 1, 2, 8] [([0],8), ([1],8), ([2],8), ([0, 1, 2, 8],0)],
  piece 12 [0, 1, 2, 3, 9, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([9],11), ([0, 1, 2, 3, 9, 11],9), ([0, 1, 2, 3, 9, 11],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C067.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C067.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case067

namespace Case068

private def charts : List CategoricalPiece := [
  piece 12 [0, 2, 4] [([0],4), ([2],4), ([0, 2, 4],0)],
  piece 12 [0, 1, 2, 5, 6] [([0],5), ([1],6), ([0, 5],2), ([0, 2, 5],6), ([0, 1, 2, 5, 6],1), ([0, 1, 2, 5, 6],3), ([0, 1, 2, 5, 6],0)],
  piece 12 [1, 2, 7] [([1],7), ([2],7), ([1, 2, 7],1), ([1, 2, 7],3), ([1, 2, 7],0)],
  piece 12 [0, 1, 2, 8] [([0],8), ([1],8), ([2],8), ([0, 1, 2, 8],0)],
  piece 12 [0, 1, 2, 3, 9, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([9],11), ([0, 1, 2, 3, 9, 11],9), ([0, 1, 2, 3, 9, 11],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C068.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C068.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case068

namespace Case069

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  piece 12 [0, 1, 2, 5, 6] [([1],5), ([2],6), ([1, 5],0), ([0, 1, 5],6), ([0, 1, 2, 5, 6],0)],
  piece 12 [0, 2, 7] [([0],7), ([2],7), ([0, 2, 7],0)],
  piece 12 [0, 1, 2, 8] [([0],8), ([1],8), ([2],8), ([0, 1, 2, 8],0)],
  piece 12 [0, 1, 2, 3, 9, 11] [([1],3), ([2],11), ([1, 3],0), ([0, 1, 3],11), ([9],11), ([0, 1, 2, 3, 9, 11],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C069.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C069.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case069

namespace Case070

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 3, 5, 10] [([0],3), ([1],5), ([0, 3],10), ([1, 5],10), ([0, 1, 3, 5, 10],3), ([0, 1, 3, 5, 10],0)],
  piece 11 [0, 1, 2, 4, 7, 10] [([1],7), ([2],0), ([1, 7],0), ([0, 1, 2, 7],4), ([0, 1, 2, 4, 7],10), ([0, 1, 2, 4, 7, 10],3), ([0, 1, 2, 4, 7, 10],0)],
  piece 11 [0, 1, 2, 6, 8, 10] [([0],2), ([0, 2],8), ([0, 2, 8],1), ([0, 1, 2, 8],6), ([0, 1, 2, 6, 8],10), ([0, 1, 2, 6, 8, 10],3), ([0, 1, 2, 6, 8, 10],0)],
  piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C070.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C070.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [924, 992, 896, 0, 0, 0, 0, 0, 0, 0, 632] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case070

namespace Case071

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 3, 4, 10] [([0],3), ([1],4), ([0, 3],10), ([1, 4],10), ([0, 1, 3, 4, 10],3), ([0, 1, 3, 4, 10],0)],
  piece 11 [0, 1, 2, 5, 7, 10] [([0],2), ([0, 2],7), ([0, 2, 7],1), ([0, 1, 2, 7],5), ([0, 1, 2, 5, 7],10), ([0, 1, 2, 5, 7, 10],3), ([0, 1, 2, 5, 7, 10],0)],
  piece 11 [0, 1, 2, 6, 8, 10] [([0],2), ([0, 2],8), ([0, 2, 8],1), ([0, 1, 2, 8],6), ([0, 1, 2, 6, 8],10), ([0, 1, 2, 6, 8, 10],3), ([0, 1, 2, 6, 8, 10],0)],
  piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C071.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C071.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [908, 1008, 896, 0, 0, 0, 0, 0, 0, 0, 632] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case071

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
