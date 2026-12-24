module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases00

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case000

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C000.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C000.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 768, 768, 0, 0, 0, 0, 0, 0, 0, 760] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [508, 384, 0, 0, 0, 0, 0, 0, 0, 380] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![2, 3, 4, 5, 6, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case000

namespace Case001

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C001.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C001.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 2040, 1536, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [504, 1016, 768, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 3 9
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case001

namespace Case002

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4, 11] [([0],11), ([1],4), ([1, 4],11), ([0, 1, 4, 11],0)],
  piece 12 [0, 1, 5, 11] [([0],11), ([1],5), ([1, 5],11), ([0, 1, 5, 11],0)],
  piece 12 [0, 1, 6, 11] [([0],11), ([1],6), ([1, 6],11), ([0, 1, 6, 11],0)],
  piece 12 [0, 1, 2, 7, 8, 11] [([0],11), ([1],7), ([2],8), ([1, 7],11), ([2, 8],11), ([0, 1, 2, 7, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([1],3), ([2],10), ([1, 3],0), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C002.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C002.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case002

namespace Case003

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4, 11] [([0],4), ([1],11), ([0, 4],11), ([0, 1, 4, 11],4), ([0, 1, 4, 11],0)],
  piece 12 [0, 1, 5, 11] [([0],5), ([1],11), ([0, 5],11), ([0, 1, 5, 11],4), ([0, 1, 5, 11],0)],
  piece 12 [0, 1, 6, 11] [([0],6), ([1],11), ([0, 6],11), ([0, 1, 6, 11],4), ([0, 1, 6, 11],0)],
  piece 12 [0, 1, 2, 7, 8, 11] [([1],11), ([2],8), ([2, 8],0), ([0, 2, 8],7), ([0, 2, 7, 8],11), ([0, 1, 2, 7, 8, 11],4), ([0, 1, 2, 7, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([0],3), ([2],10), ([0, 3],1), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],4), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C003.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C003.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case003

namespace Case004

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  piece 12 [0, 1, 5] [([0],5), ([1],5), ([0, 1, 5],0)],
  piece 12 [0, 1, 6] [([0],6), ([1],6), ([0, 1, 6],0)],
  piece 12 [0, 1, 2, 7, 8] [([1],7), ([2],8), ([1, 7],0), ([0, 1, 7],8), ([0, 1, 2, 7, 8],0)],
  piece 12 [0, 1, 2, 3, 9, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([9],11), ([0, 1, 2, 3, 9, 11],9), ([0, 1, 2, 3, 9, 11],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C004.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C004.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case004

namespace Case005

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C005.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C005.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1784, 776, 2032, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [888, 384, 1016, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 3 9
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 8, 9] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case005

namespace Case006

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  piece 12 [0, 1, 5] [([0],5), ([1],5), ([0, 1, 5],0)],
  piece 12 [0, 1, 6] [([0],6), ([1],6), ([0, 1, 6],0)],
  piece 12 [0, 1, 2, 7, 8] [([1],7), ([2],8), ([1, 7],0), ([0, 1, 7],8), ([0, 1, 2, 7, 8],0)],
  piece 12 [0, 1, 2, 3, 9, 11] [([1],3), ([2],11), ([1, 3],0), ([0, 1, 3],11), ([9],11), ([0, 1, 2, 3, 9, 11],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C006.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C006.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case006

namespace Case007

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C007.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C007.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [2040, 536, 2016, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [1016, 264, 1008, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 3 9
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![4, 5, 6, 7, 8, 9] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case007

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
