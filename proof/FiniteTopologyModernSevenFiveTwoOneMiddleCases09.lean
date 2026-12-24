module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases07

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case072

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4, 11] [([0],4), ([1],11), ([0, 4],11), ([0, 1, 4, 11],4), ([0, 1, 4, 11],0)],
  piece 12 [0, 1, 2, 5, 6, 11] [([1],11), ([2],6), ([2, 6],0), ([0, 2, 6],5), ([0, 2, 5, 6],11), ([0, 1, 2, 5, 6, 11],4), ([0, 1, 2, 5, 6, 11],0)],
  piece 12 [0, 2, 7] [([0],7), ([2],7), ([0, 2, 7],0)],
  piece 12 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([0],3), ([2],10), ([0, 3],1), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],4), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C072.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C072.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case072

namespace Case073

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  piece 12 [0, 1, 2, 5, 6] [([1],5), ([2],6), ([1, 5],0), ([0, 1, 5],6), ([0, 1, 2, 5, 6],0)],
  piece 12 [0, 2, 7] [([0],7), ([2],7), ([0, 2, 7],0)],
  piece 12 [0, 1, 2, 3, 8, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([8],11), ([0, 1, 2, 3, 8, 11],8), ([0, 1, 2, 3, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C073.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C073.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case073

namespace Case074

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  piece 12 [0, 1, 5] [([0],5), ([1],5), ([0, 1, 5],0)],
  piece 12 [0, 1, 2, 6, 7] [([0],6), ([1],7), ([0, 6],2), ([0, 2, 6],7), ([0, 1, 2, 6, 7],1), ([0, 1, 2, 6, 7],3), ([0, 1, 2, 6, 7],0)],
  piece 12 [0, 1, 2, 3, 8, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([8],11), ([0, 1, 2, 3, 8, 11],8), ([0, 1, 2, 3, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C074.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C074.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case074

namespace Case075

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 2, 4, 5] [([1],4), ([2],5), ([1, 4],0), ([0, 1, 4],5), ([0, 1, 2, 4, 5],0)],
  piece 12 [0, 2, 6] [([0],6), ([2],6), ([0, 2, 6],0)],
  piece 12 [0, 2, 7] [([0],7), ([2],7), ([0, 2, 7],0)],
  piece 12 [0, 1, 2, 3, 8, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([8],11), ([0, 1, 2, 3, 8, 11],8), ([0, 1, 2, 3, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C075.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C075.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case075

namespace Case076

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  piece 12 [0, 2, 5] [([0],5), ([2],5), ([0, 2, 5],0)],
  piece 12 [0, 1, 2, 6, 7] [([0],6), ([1],7), ([0, 6],2), ([0, 2, 6],7), ([0, 1, 2, 6, 7],1), ([0, 1, 2, 6, 7],3), ([0, 1, 2, 6, 7],0)],
  piece 12 [0, 1, 2, 3, 8, 11] [([1],3), ([2],11), ([1, 3],0), ([0, 1, 3],11), ([8],11), ([0, 1, 2, 3, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C076.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C076.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case076

namespace Case077

private def charts : List CategoricalPiece := [
  piece 12 [0, 2, 4] [([0],4), ([2],4), ([0, 2, 4],0)],
  piece 12 [0, 2, 5] [([0],5), ([2],5), ([0, 2, 5],0)],
  piece 12 [0, 1, 2, 6, 7] [([0],6), ([1],7), ([0, 6],2), ([0, 2, 6],7), ([0, 1, 2, 6, 7],1), ([0, 1, 2, 6, 7],3), ([0, 1, 2, 6, 7],0)],
  piece 12 [0, 1, 2, 3, 8, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([8],11), ([0, 1, 2, 3, 8, 11],8), ([0, 1, 2, 3, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C077.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C077.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case077

namespace Case078

private def charts : List CategoricalPiece := [
  piece 12 [0, 2, 4] [([0],4), ([2],4), ([0, 2, 4],0)],
  piece 12 [0, 1, 2, 5, 6] [([0],5), ([1],6), ([0, 5],2), ([0, 2, 5],6), ([0, 1, 2, 5, 6],1), ([0, 1, 2, 5, 6],3), ([0, 1, 2, 5, 6],0)],
  piece 12 [1, 2, 7] [([1],7), ([2],7), ([1, 2, 7],1), ([1, 2, 7],3), ([1, 2, 7],0)],
  piece 12 [0, 1, 2, 3, 8, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([8],11), ([0, 1, 2, 3, 8, 11],8), ([0, 1, 2, 3, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C078.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C078.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case078

namespace Case079

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  piece 12 [0, 1, 2, 5, 6] [([1],5), ([2],6), ([1, 5],0), ([0, 1, 5],6), ([0, 1, 2, 5, 6],0)],
  piece 12 [0, 2, 7] [([0],7), ([2],7), ([0, 2, 7],0)],
  piece 12 [0, 1, 2, 3, 8, 11] [([1],3), ([2],11), ([1, 3],0), ([0, 1, 3],11), ([8],11), ([0, 1, 2, 3, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C079.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C079.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case079

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
