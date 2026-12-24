module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases15

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case152

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 2, 4, 5, 11] [([0],11), ([1],4), ([2],5), ([1, 4],11), ([2, 5],11), ([0, 1, 2, 4, 5, 11],0)],
  piece 12 [0, 1, 2, 6, 11] [([0],11), ([1],6), ([2],6), ([1, 2, 6],11), ([0, 1, 2, 6, 11],0)],
  piece 12 [0, 1, 2, 7, 11] [([0],11), ([1],7), ([2],7), ([1, 2, 7],11), ([0, 1, 2, 7, 11],0)],
  piece 12 [0, 1, 2, 8, 11] [([0],11), ([1],8), ([2],8), ([1, 2, 8],11), ([0, 1, 2, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([1],3), ([2],10), ([1, 3],0), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C152.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C152.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case152

namespace Case153

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C153.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C153.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [996, 1016, 768, 0, 0, 0, 0, 0, 0, 0, 760] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [496, 508, 0, 0, 0, 0, 0, 0, 0, 380] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![2, 3, 4, 5, 6, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case153

namespace Case154

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C154.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C154.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 1008, 768, 0, 0, 0, 0, 0, 0, 0, 744] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [508, 504, 0, 0, 0, 0, 0, 0, 0, 372] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case154

namespace Case155

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 2, 4, 5] [([1],4), ([2],5), ([1, 4],0), ([0, 1, 4],5), ([0, 1, 2, 4, 5],0)],
  piece 12 [0, 1, 2, 6] [([0],6), ([1],6), ([2],6), ([0, 1, 2, 6],0)],
  piece 12 [0, 1, 2, 7] [([0],7), ([1],7), ([2],7), ([0, 1, 2, 7],0)],
  piece 12 [0, 1, 2, 8] [([0],8), ([1],8), ([2],8), ([0, 1, 2, 8],0)],
  piece 12 [0, 1, 2, 3, 9, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([9],11), ([0, 1, 2, 3, 9, 11],9), ([0, 1, 2, 3, 9, 11],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C155.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C155.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case155

namespace Case156

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C156.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C156.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 1992, 2032, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [504, 992, 1016, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 3 9
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case156

namespace Case157

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C157.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C157.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [984, 2024, 2032, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [488, 1008, 1016, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 3 9
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![4, 5, 6, 7, 8, 9] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case157

namespace Case158

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C158.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C158.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [2040, 984, 2016, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [1016, 488, 1008, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 3 9
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![4, 5, 6, 7, 8, 9] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case158

namespace Case159

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 2, 4, 5, 11] [([0],11), ([1],4), ([2],5), ([1, 4],11), ([2, 5],11), ([0, 1, 2, 4, 5, 11],0)],
  piece 12 [0, 1, 2, 6, 11] [([0],11), ([1],6), ([2],6), ([1, 2, 6],11), ([0, 1, 2, 6, 11],0)],
  piece 12 [0, 1, 2, 7, 11] [([0],11), ([1],7), ([2],7), ([1, 2, 7],11), ([0, 1, 2, 7, 11],0)],
  piece 12 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([1],3), ([2],10), ([1, 3],0), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C159.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C159.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case159

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
