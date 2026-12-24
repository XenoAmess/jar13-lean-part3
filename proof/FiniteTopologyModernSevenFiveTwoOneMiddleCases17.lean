module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases13
public import FiniteTopologyModernSevenSingleMiddleCases14

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case136

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 2, 4, 5, 11] [([0],11), ([1],4), ([2],5), ([1, 4],11), ([2, 5],11), ([0, 1, 2, 4, 5, 11],0)],
  piece 12 [0, 2, 6, 11] [([0],11), ([2],6), ([2, 6],11), ([0, 2, 6, 11],0)],
  piece 12 [0, 1, 2, 7, 11] [([0],11), ([1],7), ([2],7), ([1, 2, 7],11), ([0, 1, 2, 7, 11],0)],
  piece 12 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([1],3), ([2],10), ([1, 3],0), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C136.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C136.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case136

namespace Case137

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C137.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C137.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 1008, 896, 0, 0, 0, 0, 0, 0, 0, 584] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [508, 504, 0, 0, 0, 0, 0, 0, 0, 292] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case137

namespace Case138

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 2, 4, 5] [([1],4), ([2],5), ([1, 4],0), ([0, 1, 4],5), ([0, 1, 2, 4, 5],0)],
  piece 12 [0, 2, 6] [([0],6), ([2],6), ([0, 2, 6],0)],
  piece 12 [0, 1, 2, 7] [([0],7), ([1],7), ([2],7), ([0, 1, 2, 7],0)],
  piece 12 [0, 1, 2, 3, 8, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([8],11), ([0, 1, 2, 3, 8, 11],8), ([0, 1, 2, 3, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C138.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C138.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case138

namespace Case139

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  piece 12 [0, 1, 2, 5, 6] [([0],5), ([1],6), ([0, 5],2), ([0, 2, 5],6), ([0, 1, 2, 5, 6],1), ([0, 1, 2, 5, 6],3), ([0, 1, 2, 5, 6],0)],
  piece 12 [0, 1, 2, 7] [([0],7), ([1],7), ([2],7), ([0, 1, 2, 7],0)],
  piece 12 [0, 1, 2, 3, 8, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([8],11), ([0, 1, 2, 3, 8, 11],8), ([0, 1, 2, 3, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C139.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C139.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case139

namespace Case140

private def charts : List CategoricalPiece := [
  piece 12 [0, 2, 4] [([0],4), ([2],4), ([0, 2, 4],0)],
  piece 12 [0, 1, 2, 5, 6] [([0],5), ([1],6), ([0, 5],2), ([0, 2, 5],6), ([0, 1, 2, 5, 6],1), ([0, 1, 2, 5, 6],3), ([0, 1, 2, 5, 6],0)],
  piece 12 [0, 1, 2, 7] [([0],7), ([1],7), ([2],7), ([0, 1, 2, 7],0)],
  piece 12 [0, 1, 2, 3, 8, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([8],11), ([0, 1, 2, 3, 8, 11],8), ([0, 1, 2, 3, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C140.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C140.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case140

namespace Case141

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 2, 3, 6, 10] [([1],6), ([2],0), ([1, 6],0), ([0, 1, 2, 6],3), ([0, 1, 2, 3, 6],10), ([0, 1, 2, 3, 6, 10],3), ([0, 1, 2, 3, 6, 10],0)],
  piece 11 [0, 1, 2, 4, 7, 10] [([0],2), ([0, 2],7), ([0, 2, 7],1), ([0, 1, 2, 7],4), ([0, 1, 2, 4, 7],10), ([0, 1, 2, 4, 7, 10],3), ([0, 1, 2, 4, 7, 10],0)],
  piece 11 [0, 1, 2, 5, 8, 10] [([0],2), ([0, 2],8), ([0, 2, 8],1), ([0, 1, 2, 8],5), ([0, 1, 2, 5, 8],10), ([0, 1, 2, 5, 8, 10],3), ([0, 1, 2, 5, 8, 10],0)],
  piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C141.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C141.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [972, 1008, 960, 0, 0, 0, 0, 0, 0, 0, 568] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case141

namespace Case142

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C142.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C142.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 1008, 960, 0, 0, 0, 0, 0, 0, 0, 520] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [508, 504, 0, 0, 0, 0, 0, 0, 0, 260] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case142

namespace Case143

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 2, 4, 5] [([1],4), ([2],5), ([1, 4],0), ([0, 1, 4],5), ([0, 1, 2, 4, 5],0)],
  piece 12 [0, 2, 6] [([0],6), ([2],6), ([0, 2, 6],0)],
  piece 12 [0, 1, 2, 3, 7, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([7],11), ([0, 1, 2, 3, 7, 11],7), ([0, 1, 2, 3, 7, 11],0)],
  piece 12 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C143.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C143.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case143

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
