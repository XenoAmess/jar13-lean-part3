module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases08
public import FiniteTopologyModernSevenSingleMiddleCases09

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case088

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C088.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C088.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 1928, 2032, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [504, 960, 1016, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 3 9
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case088

namespace Case089

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C089.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C089.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1976, 968, 2032, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [984, 480, 1016, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 3 9
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 6, 7, 8, 9] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case089

namespace Case090

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  piece 12 [0, 1, 2, 5, 6] [([1],5), ([2],6), ([1, 5],0), ([0, 1, 5],6), ([0, 1, 2, 5, 6],0)],
  piece 12 [0, 1, 2, 7] [([0],7), ([1],7), ([2],7), ([0, 1, 2, 7],0)],
  piece 12 [0, 1, 2, 8] [([0],8), ([1],8), ([2],8), ([0, 1, 2, 8],0)],
  piece 12 [0, 1, 2, 3, 9, 11] [([1],3), ([2],11), ([1, 3],0), ([0, 1, 3],11), ([9],11), ([0, 1, 2, 3, 9, 11],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C090.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C090.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case090

namespace Case091

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C091.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C091.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [2040, 920, 2016, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [1016, 456, 1008, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 3 9
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![4, 5, 6, 7, 8, 9] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case091

namespace Case092

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4, 11] [([0],11), ([1],4), ([1, 4],11), ([0, 1, 4, 11],0)],
  piece 12 [0, 1, 2, 5, 6, 11] [([0],11), ([1],5), ([2],6), ([1, 5],11), ([2, 6],11), ([0, 1, 2, 5, 6, 11],0)],
  piece 12 [0, 1, 2, 7, 11] [([0],11), ([1],7), ([2],7), ([1, 2, 7],11), ([0, 1, 2, 7, 11],0)],
  piece 12 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([1],3), ([2],10), ([1, 3],0), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C092.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C092.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case092

namespace Case093

private def firstEntry : FirstBeatCoverEntry :=
  ⟨[480, 508, 0, 0, 0, 0, 0, 0, 0, 316], ⟨[6, 10, 18, 33, 34, 65, 129, 257, 516],[⟨4,5,true⟩,⟨5,1,false⟩,⟨6,7,true⟩,⟨7,1,false⟩,⟨11,12,true⟩,⟨12,0,false⟩,⟨14,15,true⟩,⟨15,0,false⟩,⟨17,18,true⟩,⟨18,0,false⟩,⟨0,9,true⟩,⟨9,8,false⟩,⟨8,10,true⟩,⟨10,1,false⟩,⟨1,3,true⟩,⟨3,2,false⟩,⟨2,21,true⟩,⟨20,21,true⟩]⟩, ⟨[6, 33, 66, 130, 258, 520, 528, 544, 768],[⟨0,9,true⟩,⟨2,3,true⟩,⟨3,1,false⟩,⟨4,22,true⟩,⟨6,23,true⟩,⟨9,8,false⟩,⟨8,24,true⟩,⟨11,13,true⟩,⟨13,1,false⟩,⟨14,16,true⟩,⟨16,1,false⟩,⟨1,19,true⟩,⟨19,17,false⟩,⟨17,25,true⟩,⟨22,20,false⟩,⟨23,20,false⟩,⟨24,20,false⟩,⟨20,25,true⟩]⟩⟩

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C093.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C093.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [964, 1016, 896, 0, 0, 0, 0, 0, 0, 0, 632] := orderCheck_sound (by decide +kernel)
  let core : StrictOrder 10 firstEntry.rows := orderCheck_sound (by decide +kernel)
  have first := firstEntry.sound (by decide +kernel) core
  have whole := (cover_iff_certified_beat_deletion target core 2 0
    (by decide +kernel) (by decide +kernel) 1 2).mpr first
  exact reject_shallow_five_target ord target (by decide +kernel) whole actual

#print axioms excluded

end Case093

namespace Case094

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4, 11] [([0],4), ([1],11), ([0, 4],11), ([0, 1, 4, 11],4), ([0, 1, 4, 11],0)],
  piece 12 [0, 1, 2, 5, 6, 11] [([1],11), ([2],6), ([2, 6],0), ([0, 2, 6],5), ([0, 2, 5, 6],11), ([0, 1, 2, 5, 6, 11],4), ([0, 1, 2, 5, 6, 11],0)],
  piece 12 [0, 1, 2, 7, 11] [([0],7), ([1],11), ([2],7), ([0, 2, 7],11), ([0, 1, 2, 7, 11],4), ([0, 1, 2, 7, 11],0)],
  piece 12 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([0],3), ([2],10), ([0, 3],1), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],4), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C094.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C094.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case094

namespace Case095

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  piece 12 [0, 1, 2, 5, 6] [([1],5), ([2],6), ([1, 5],0), ([0, 1, 5],6), ([0, 1, 2, 5, 6],0)],
  piece 12 [0, 1, 2, 7] [([0],7), ([1],7), ([2],7), ([0, 1, 2, 7],0)],
  piece 12 [0, 1, 2, 3, 8, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([8],11), ([0, 1, 2, 3, 8, 11],8), ([0, 1, 2, 3, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C095.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C095.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case095

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
