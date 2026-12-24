module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases02
public import FiniteTopologyModernSevenSingleMiddleCases03

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case024

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 3, 6, 10] [([0],3), ([1],6), ([0, 3],10), ([1, 6],10), ([0, 1, 3, 6, 10],3), ([0, 1, 3, 6, 10],0)],
  piece 11 [0, 1, 4, 7, 10] [([1],7), ([1, 7],0), ([0, 1, 7],4), ([0, 1, 4, 7],10), ([0, 1, 4, 7, 10],3), ([0, 1, 4, 7, 10],0)],
  piece 11 [0, 1, 2, 5, 8, 10] [([1],8), ([2],0), ([1, 8],0), ([0, 1, 2, 8],5), ([0, 1, 2, 5, 8],10), ([0, 1, 2, 5, 8, 10],3), ([0, 1, 2, 5, 8, 10],0)],
  piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C024.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C024.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [956, 960, 768, 0, 0, 0, 0, 0, 0, 0, 632] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case024

namespace Case025

private def charts : List CategoricalPiece := [
  piece 12 [0, 2, 4, 11] [([0],11), ([2],4), ([2, 4],11), ([0, 2, 4, 11],0)],
  piece 12 [0, 2, 5, 11] [([0],11), ([2],5), ([2, 5],11), ([0, 2, 5, 11],0)],
  piece 12 [0, 2, 6, 11] [([0],11), ([2],6), ([2, 6],11), ([0, 2, 6, 11],0)],
  piece 12 [0, 1, 2, 7, 8, 11] [([0],11), ([1],8), ([1, 8],2), ([1, 2, 8],7), ([1, 2, 7, 8],11), ([0, 1, 2, 7, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([1],3), ([2],10), ([1, 3],0), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C025.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C025.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case025

namespace Case026

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4, 11] [([0],11), ([1],4), ([1, 4],11), ([0, 1, 4, 11],0)],
  piece 12 [0, 1, 5, 11] [([0],11), ([1],5), ([1, 5],11), ([0, 1, 5, 11],0)],
  piece 12 [0, 1, 2, 6, 7, 11] [([0],11), ([1],6), ([2],7), ([1, 6],11), ([2, 7],11), ([0, 1, 2, 6, 7, 11],0)],
  piece 12 [0, 1, 2, 8, 11] [([0],11), ([1],8), ([2],8), ([1, 2, 8],11), ([0, 1, 2, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([1],3), ([2],10), ([1, 3],0), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C026.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C026.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case026

namespace Case027

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C027.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C027.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [900, 1016, 768, 0, 0, 0, 0, 0, 0, 0, 760] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [448, 508, 0, 0, 0, 0, 0, 0, 0, 380] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![2, 3, 4, 5, 6, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case027

namespace Case028

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4, 11] [([0],4), ([1],11), ([0, 4],11), ([0, 1, 4, 11],4), ([0, 1, 4, 11],0)],
  piece 12 [0, 1, 5, 11] [([0],5), ([1],11), ([0, 5],11), ([0, 1, 5, 11],4), ([0, 1, 5, 11],0)],
  piece 12 [0, 1, 2, 6, 7, 11] [([1],11), ([2],7), ([2, 7],0), ([0, 2, 7],6), ([0, 2, 6, 7],11), ([0, 1, 2, 6, 7, 11],4), ([0, 1, 2, 6, 7, 11],0)],
  piece 12 [0, 1, 2, 8, 11] [([0],8), ([1],11), ([2],8), ([0, 2, 8],11), ([0, 1, 2, 8, 11],4), ([0, 1, 2, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([0],3), ([2],10), ([0, 3],1), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],4), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C028.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C028.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case028

namespace Case029

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  piece 12 [0, 1, 5] [([0],5), ([1],5), ([0, 1, 5],0)],
  piece 12 [0, 1, 2, 6, 7] [([1],6), ([2],7), ([1, 6],0), ([0, 1, 6],7), ([0, 1, 2, 6, 7],0)],
  piece 12 [0, 1, 2, 8] [([0],8), ([1],8), ([2],8), ([0, 1, 2, 8],0)],
  piece 12 [0, 1, 2, 3, 9, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([9],11), ([0, 1, 2, 3, 9, 11],9), ([0, 1, 2, 3, 9, 11],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C029.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C029.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case029

namespace Case030

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C030.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C030.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 1800, 2032, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [504, 896, 1016, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 3 9
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case030

namespace Case031

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C031.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C031.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1912, 904, 2032, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [952, 448, 1016, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 3 9
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 7, 8, 9] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case031

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
