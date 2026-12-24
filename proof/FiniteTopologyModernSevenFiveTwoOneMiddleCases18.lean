module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases14
public import FiniteTopologyModernSevenSingleMiddleCases15

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case144

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  piece 12 [0, 1, 2, 5, 6] [([0],5), ([1],6), ([0, 5],2), ([0, 2, 5],6), ([0, 1, 2, 5, 6],1), ([0, 1, 2, 5, 6],3), ([0, 1, 2, 5, 6],0)],
  piece 12 [0, 1, 2, 3, 7, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([7],11), ([0, 1, 2, 3, 7, 11],7), ([0, 1, 2, 3, 7, 11],0)],
  piece 12 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C144.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C144.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case144

namespace Case145

private def charts : List CategoricalPiece := [
  piece 12 [0, 2, 4] [([0],4), ([2],4), ([0, 2, 4],0)],
  piece 12 [0, 1, 2, 5, 6] [([0],5), ([1],6), ([0, 5],2), ([0, 2, 5],6), ([0, 1, 2, 5, 6],1), ([0, 1, 2, 5, 6],3), ([0, 1, 2, 5, 6],0)],
  piece 12 [0, 1, 2, 3, 7, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([7],11), ([0, 1, 2, 3, 7, 11],7), ([0, 1, 2, 3, 7, 11],0)],
  piece 12 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C145.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C145.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case145

namespace Case146

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4, 11] [([0],11), ([1],4), ([1, 4],11), ([0, 1, 4, 11],0)],
  piece 12 [0, 1, 2, 5, 6, 11] [([0],11), ([1],6), ([1, 6],2), ([1, 2, 6],5), ([1, 2, 5, 6],11), ([0, 1, 2, 5, 6, 11],0)],
  piece 12 [0, 1, 2, 7, 11] [([0],11), ([1],7), ([2],7), ([1, 2, 7],11), ([0, 1, 2, 7, 11],0)],
  piece 12 [0, 1, 2, 8, 11] [([0],11), ([1],8), ([2],8), ([1, 2, 8],11), ([0, 1, 2, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([1],3), ([2],10), ([1, 3],0), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C146.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C146.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case146

namespace Case147

private def charts : List CategoricalPiece := [
  piece 12 [0, 2, 4, 11] [([0],11), ([2],4), ([2, 4],11), ([0, 2, 4, 11],0)],
  piece 12 [0, 1, 2, 5, 6, 11] [([0],11), ([1],6), ([1, 6],2), ([1, 2, 6],5), ([1, 2, 5, 6],11), ([0, 1, 2, 5, 6, 11],0)],
  piece 12 [0, 1, 2, 7, 11] [([0],11), ([1],7), ([2],7), ([1, 2, 7],11), ([0, 1, 2, 7, 11],0)],
  piece 12 [0, 1, 2, 8, 11] [([0],11), ([1],8), ([2],8), ([1, 2, 8],11), ([0, 1, 2, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([1],3), ([2],10), ([1, 3],0), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C147.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C147.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case147

namespace Case148

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4, 11] [([0],11), ([1],4), ([1, 4],11), ([0, 1, 4, 11],0)],
  piece 12 [0, 1, 2, 5, 6, 11] [([0],11), ([1],6), ([1, 6],2), ([1, 2, 6],5), ([1, 2, 5, 6],11), ([0, 1, 2, 5, 6, 11],0)],
  piece 12 [0, 1, 2, 7, 11] [([0],11), ([1],7), ([2],7), ([1, 2, 7],11), ([0, 1, 2, 7, 11],0)],
  piece 12 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([1],3), ([2],10), ([1, 3],0), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C148.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C148.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case148

namespace Case149

private def charts : List CategoricalPiece := [
  piece 12 [0, 2, 4, 11] [([0],11), ([2],4), ([2, 4],11), ([0, 2, 4, 11],0)],
  piece 12 [0, 1, 2, 5, 6, 11] [([0],11), ([1],6), ([1, 6],2), ([1, 2, 6],5), ([1, 2, 5, 6],11), ([0, 1, 2, 5, 6, 11],0)],
  piece 12 [0, 1, 2, 7, 11] [([0],11), ([1],7), ([2],7), ([1, 2, 7],11), ([0, 1, 2, 7, 11],0)],
  piece 12 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([1],3), ([2],10), ([1, 3],0), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C149.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C149.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case149

namespace Case150

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4, 11] [([0],11), ([1],4), ([1, 4],11), ([0, 1, 4, 11],0)],
  piece 12 [0, 1, 2, 5, 6, 11] [([0],11), ([1],6), ([1, 6],2), ([1, 2, 6],5), ([1, 2, 5, 6],11), ([0, 1, 2, 5, 6, 11],0)],
  piece 12 [0, 1, 2, 3, 7] [([0],3), ([1],3), ([2],7), ([0, 1, 3],7), ([0, 1, 2, 3, 7],0)],
  piece 12 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([1],3), ([2],10), ([1, 3],0), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C150.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C150.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case150

namespace Case151

private def charts : List CategoricalPiece := [
  piece 12 [0, 2, 4, 11] [([0],11), ([2],4), ([2, 4],11), ([0, 2, 4, 11],0)],
  piece 12 [0, 1, 2, 5, 6, 11] [([0],11), ([1],6), ([1, 6],2), ([1, 2, 6],5), ([1, 2, 5, 6],11), ([0, 1, 2, 5, 6, 11],0)],
  piece 12 [0, 1, 2, 3, 7] [([0],3), ([1],3), ([2],7), ([0, 1, 3],7), ([0, 1, 2, 3, 7],0)],
  piece 12 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([1],3), ([2],10), ([1, 3],0), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C151.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C151.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case151

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
