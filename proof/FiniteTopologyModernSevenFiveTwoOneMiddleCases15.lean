module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases12

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case120

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C120.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C120.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 1008, 768, 0, 0, 0, 0, 0, 0, 0, 648] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [508, 504, 0, 0, 0, 0, 0, 0, 0, 324] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case120

namespace Case121

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C121.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C121.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 1008, 896, 0, 0, 0, 0, 0, 0, 0, 520] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [508, 504, 0, 0, 0, 0, 0, 0, 0, 260] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case121

namespace Case122

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 3, 6, 10] [([1],6), ([1, 6],0), ([0, 1, 6],3), ([0, 1, 3, 6],10), ([0, 1, 3, 6, 10],3), ([0, 1, 3, 6, 10],0)],
  piece 11 [0, 1, 4, 7, 10] [([0],7), ([0, 7],1), ([0, 1, 7],4), ([0, 1, 4, 7],10), ([0, 1, 4, 7, 10],3), ([0, 1, 4, 7, 10],0)],
  piece 11 [0, 1, 2, 5, 8, 10] [([0],2), ([0, 2],8), ([0, 2, 8],1), ([0, 1, 2, 8],5), ([0, 1, 2, 5, 8],10), ([0, 1, 2, 5, 8, 10],3), ([0, 1, 2, 5, 8, 10],0)],
  piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C122.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C122.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [972, 1008, 768, 0, 0, 0, 0, 0, 0, 0, 568] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case122

namespace Case123

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4, 11] [([0],11), ([1],4), ([1, 4],11), ([0, 1, 4, 11],0)],
  piece 12 [0, 2, 5, 11] [([0],11), ([2],5), ([2, 5],11), ([0, 2, 5, 11],0)],
  piece 12 [0, 1, 2, 6, 7, 11] [([0],11), ([1],7), ([1, 7],2), ([1, 2, 7],6), ([1, 2, 6, 7],11), ([0, 1, 2, 6, 7, 11],0)],
  piece 12 [0, 1, 2, 8, 11] [([0],11), ([1],8), ([2],8), ([1, 2, 8],11), ([0, 1, 2, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([1],3), ([2],10), ([1, 3],0), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C123.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C123.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case123

namespace Case124

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4, 11] [([0],4), ([1],11), ([0, 4],11), ([0, 1, 4, 11],4), ([0, 1, 4, 11],0)],
  piece 12 [0, 2, 5] [([0],5), ([2],5), ([0, 2, 5],0)],
  piece 12 [0, 1, 2, 6, 7, 11] [([0],6), ([1],11), ([0, 6],2), ([0, 2, 6],7), ([0, 2, 6, 7],11), ([0, 1, 2, 6, 7, 11],4), ([0, 1, 2, 6, 7, 11],0)],
  piece 12 [0, 1, 2, 8, 11] [([0],8), ([1],11), ([2],8), ([0, 2, 8],11), ([0, 1, 2, 8, 11],4), ([0, 1, 2, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([0],3), ([2],10), ([0, 3],1), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],4), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C124.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C124.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case124

namespace Case125

private def charts : List CategoricalPiece := [
  piece 12 [0, 2, 4, 11] [([0],11), ([2],4), ([2, 4],11), ([0, 2, 4, 11],0)],
  piece 12 [0, 1, 2, 5, 6, 11] [([0],11), ([1],6), ([1, 6],2), ([1, 2, 6],5), ([1, 2, 5, 6],11), ([0, 1, 2, 5, 6, 11],0)],
  piece 12 [1, 2, 7] [([1],7), ([2],7), ([1, 2, 7],1), ([1, 2, 7],3), ([1, 2, 7],0)],
  piece 12 [0, 1, 2, 8, 11] [([0],11), ([1],8), ([2],8), ([1, 2, 8],11), ([0, 1, 2, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([1],3), ([2],10), ([1, 3],0), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C125.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C125.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case125

namespace Case126

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  piece 12 [0, 2, 5] [([0],5), ([2],5), ([0, 2, 5],0)],
  piece 12 [0, 1, 2, 6, 7] [([0],6), ([1],7), ([0, 6],2), ([0, 2, 6],7), ([0, 1, 2, 6, 7],1), ([0, 1, 2, 6, 7],3), ([0, 1, 2, 6, 7],0)],
  piece 12 [0, 1, 2, 8] [([0],8), ([1],8), ([2],8), ([0, 1, 2, 8],0)],
  piece 12 [0, 1, 2, 3, 9, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([9],11), ([0, 1, 2, 3, 9, 11],9), ([0, 1, 2, 3, 9, 11],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C126.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C126.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case126

namespace Case127

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 3, 6, 10] [([1],6), ([1, 6],0), ([0, 1, 6],3), ([0, 1, 3, 6],10), ([0, 1, 3, 6, 10],3), ([0, 1, 3, 6, 10],0)],
  piece 11 [0, 1, 2, 4, 7, 10] [([0],2), ([0, 2],7), ([0, 2, 7],1), ([0, 1, 2, 7],4), ([0, 1, 2, 4, 7],10), ([0, 1, 2, 4, 7, 10],3), ([0, 1, 2, 4, 7, 10],0)],
  piece 11 [0, 1, 2, 5, 8, 10] [([0],2), ([0, 2],8), ([0, 2, 8],1), ([0, 1, 2, 8],5), ([0, 1, 2, 5, 8],10), ([0, 1, 2, 5, 8, 10],3), ([0, 1, 2, 5, 8, 10],0)],
  piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C127.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C127.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [972, 1008, 896, 0, 0, 0, 0, 0, 0, 0, 568] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case127

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
