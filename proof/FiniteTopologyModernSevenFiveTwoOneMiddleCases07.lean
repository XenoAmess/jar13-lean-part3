module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases05
public import FiniteTopologyModernSevenSingleMiddleCases06

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case056

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 3, 6, 10] [([0],6), ([0, 6],1), ([0, 1, 6],3), ([0, 1, 3, 6],10), ([0, 1, 3, 6, 10],9), ([0, 1, 3, 6, 10],0)],
  piece 11 [0, 1, 4, 7, 10] [([0],7), ([0, 7],1), ([0, 1, 7],4), ([0, 1, 4, 7],10), ([0, 1, 4, 7, 10],9), ([0, 1, 4, 7, 10],0)],
  piece 11 [0, 1, 2, 5, 8, 10] [([0],2), ([0, 2],8), ([0, 2, 8],1), ([0, 1, 2, 8],5), ([0, 1, 2, 5, 8],10), ([0, 1, 2, 5, 8, 10],9), ([0, 1, 2, 5, 8, 10],0)],
  piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],9), ([0, 1, 2, 9, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C056.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C056.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [964, 1016, 768, 0, 0, 0, 0, 0, 0, 0, 568] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case056

namespace Case057

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 2, 4, 6] [([1],4), ([2],6), ([1, 4],0), ([0, 1, 4],6), ([0, 1, 2, 4, 6],0)],
  piece 11 [0, 1, 2, 5, 8] [([0],5), ([2],8), ([0, 5],1), ([0, 1, 5],8), ([0, 1, 2, 5, 8],1), ([0, 1, 2, 5, 8],3), ([0, 1, 2, 5, 8],0)],
  piece 11 [0, 1, 2, 7, 10] [([0],7), ([1],10), ([0, 7],2), ([0, 2, 7],10), ([0, 1, 2, 7, 10],1), ([0, 1, 2, 7, 10],3), ([0, 1, 2, 7, 10],0)],
  piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C057.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C057.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [760, 1848, 1984, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case057

namespace Case058

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 2, 4, 5] [([1],4), ([2],5), ([1, 4],0), ([0, 1, 4],5), ([0, 1, 2, 4, 5],0)],
  piece 11 [0, 1, 2, 6, 8] [([0],6), ([1],8), ([0, 6],2), ([0, 2, 6],8), ([0, 1, 2, 6, 8],1), ([0, 1, 2, 6, 8],3), ([0, 1, 2, 6, 8],0)],
  piece 11 [0, 1, 2, 7, 10] [([0],7), ([1],10), ([0, 7],2), ([0, 2, 7],10), ([0, 1, 2, 7, 10],1), ([0, 1, 2, 7, 10],3), ([0, 1, 2, 7, 10],0)],
  piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C058.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C058.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [760, 1816, 2016, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case058

namespace Case059

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 2, 4, 7] [([0],4), ([2],7), ([0, 4],1), ([0, 1, 4],7), ([0, 1, 2, 4, 7],1), ([0, 1, 2, 4, 7],3), ([0, 1, 2, 4, 7],0)],
  piece 11 [0, 1, 2, 5, 8] [([0],5), ([1],8), ([0, 5],2), ([0, 2, 5],8), ([0, 1, 2, 5, 8],1), ([0, 1, 2, 5, 8],3), ([0, 1, 2, 5, 8],0)],
  piece 11 [0, 1, 2, 6, 10] [([0],6), ([1],10), ([0, 6],2), ([0, 2, 6],10), ([0, 1, 2, 6, 10],1), ([0, 1, 2, 6, 10],3), ([0, 1, 2, 6, 10],0)],
  piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C059.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C059.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [632, 1944, 2016, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case059

namespace Case060

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4, 11] [([0],11), ([1],4), ([1, 4],11), ([0, 1, 4, 11],0)],
  piece 12 [0, 1, 2, 5, 6, 11] [([0],11), ([1],5), ([2],6), ([1, 5],11), ([2, 6],11), ([0, 1, 2, 5, 6, 11],0)],
  piece 12 [0, 2, 7, 11] [([0],11), ([2],7), ([2, 7],11), ([0, 2, 7, 11],0)],
  piece 12 [0, 1, 2, 8, 11] [([0],11), ([1],8), ([2],8), ([1, 2, 8],11), ([0, 1, 2, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([1],3), ([2],10), ([1, 3],0), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C060.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C060.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case060

namespace Case061

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 2, 4, 5, 11] [([0],11), ([1],4), ([2],5), ([1, 4],11), ([2, 5],11), ([0, 1, 2, 4, 5, 11],0)],
  piece 12 [0, 2, 6, 11] [([0],11), ([2],6), ([2, 6],11), ([0, 2, 6, 11],0)],
  piece 12 [0, 2, 7, 11] [([0],11), ([2],7), ([2, 7],11), ([0, 2, 7, 11],0)],
  piece 12 [0, 1, 2, 8, 11] [([0],11), ([1],8), ([2],8), ([1, 2, 8],11), ([0, 1, 2, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([1],3), ([2],10), ([1, 3],0), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C061.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C061.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case061

namespace Case062

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4, 11] [([0],4), ([1],11), ([0, 4],11), ([0, 1, 4, 11],4), ([0, 1, 4, 11],0)],
  piece 12 [0, 1, 2, 5, 6, 11] [([1],11), ([2],6), ([2, 6],0), ([0, 2, 6],5), ([0, 2, 5, 6],11), ([0, 1, 2, 5, 6, 11],4), ([0, 1, 2, 5, 6, 11],0)],
  piece 12 [0, 2, 7] [([0],7), ([2],7), ([0, 2, 7],0)],
  piece 12 [0, 1, 2, 8, 11] [([0],8), ([1],11), ([2],8), ([0, 2, 8],11), ([0, 1, 2, 8, 11],4), ([0, 1, 2, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([0],3), ([2],10), ([0, 3],1), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],4), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C062.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C062.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case062

namespace Case063

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  piece 12 [0, 1, 2, 5, 6] [([1],5), ([2],6), ([1, 5],0), ([0, 1, 5],6), ([0, 1, 2, 5, 6],0)],
  piece 12 [0, 2, 7] [([0],7), ([2],7), ([0, 2, 7],0)],
  piece 12 [0, 1, 2, 8] [([0],8), ([1],8), ([2],8), ([0, 1, 2, 8],0)],
  piece 12 [0, 1, 2, 3, 9, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([9],11), ([0, 1, 2, 3, 9, 11],9), ([0, 1, 2, 3, 9, 11],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C063.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C063.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case063

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
