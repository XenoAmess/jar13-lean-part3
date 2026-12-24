module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases11

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case112

private def firstEntry : FirstBeatCoverEntry :=
  ⟨[508, 496, 0, 0, 0, 0, 0, 0, 0, 284], ⟨[5, 9, 17, 18, 33, 65, 129, 257, 516],[⟨1,8,true⟩,⟨4,5,true⟩,⟨5,0,false⟩,⟨8,6,false⟩,⟨6,7,true⟩,⟨7,0,false⟩,⟨9,10,true⟩,⟨10,0,false⟩,⟨12,13,true⟩,⟨13,0,false⟩,⟨15,16,true⟩,⟨16,0,false⟩,⟨18,19,true⟩,⟨19,0,false⟩,⟨0,3,true⟩,⟨3,2,false⟩,⟨2,22,true⟩,⟨21,22,true⟩]⟩, ⟨[5, 9, 34, 66, 130, 258, 520, 528, 768],[⟨2,3,true⟩,⟨3,0,false⟩,⟨0,5,true⟩,⟨5,4,false⟩,⟨4,23,true⟩,⟨6,24,true⟩,⟨9,11,true⟩,⟨11,1,false⟩,⟨12,14,true⟩,⟨14,1,false⟩,⟨15,17,true⟩,⟨17,1,false⟩,⟨1,20,true⟩,⟨20,18,false⟩,⟨18,25,true⟩,⟨23,21,false⟩,⟨24,21,false⟩,⟨21,25,true⟩]⟩⟩

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C112.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C112.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 992, 960, 0, 0, 0, 0, 0, 0, 0, 568] := orderCheck_sound (by decide +kernel)
  let core : StrictOrder 10 firstEntry.rows := orderCheck_sound (by decide +kernel)
  have first := firstEntry.sound (by decide +kernel) core
  have whole := (cover_iff_certified_beat_deletion target core 2 0
    (by decide +kernel) (by decide +kernel) 1 2).mpr first
  exact reject_shallow_five_target ord target (by decide +kernel) whole actual

#print axioms excluded

end Case112

namespace Case113

def tips : Fin 6 → Fin 11 := ![4, 5, 6, 7, 8, 9]

private def rectangles : Fin 6 → Fin 6 → CocycleRectangle := ![
  ![⟨0,0,[]⟩, ⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C113.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C113.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 2040, 1984, 896, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_checked_rectangles target tips rectangles (by decide +kernel)) actual

#print axioms excluded

end Case113

namespace Case114

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C114.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C114.mark) 7 2 5 2) : False := by
  let parent : StrictOrder 11 [2040, 1992, 2032, 1920, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let standard : StrictOrder 11 oneMiddleFirstEntry33.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent standard ![10, 8, 9, 7, 5, 6, 4, 0, 1, 2, 3] (by decide +kernel) (by decide +kernel)
  have coversParent := (oneMiddleFirstCover33 standard).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have coversFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) OneMiddleBank.C114.mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr coversParent
  exact reject_shallow_five_source ord coversFull actual

#print axioms excluded

end Case114

namespace Case115

private def firstEntry : FirstBeatCoverEntry :=
  ⟨[508, 496, 0, 0, 0, 0, 0, 0, 0, 268], ⟨[5, 9, 17, 18, 33, 65, 129, 257, 516],[⟨1,8,true⟩,⟨4,5,true⟩,⟨5,0,false⟩,⟨8,6,false⟩,⟨6,7,true⟩,⟨7,0,false⟩,⟨9,10,true⟩,⟨10,0,false⟩,⟨12,13,true⟩,⟨13,0,false⟩,⟨15,16,true⟩,⟨16,0,false⟩,⟨18,19,true⟩,⟨19,0,false⟩,⟨0,3,true⟩,⟨3,2,false⟩,⟨2,22,true⟩,⟨21,22,true⟩]⟩, ⟨[5, 9, 17, 34, 66, 130, 258, 520, 768],[⟨2,3,true⟩,⟨3,0,false⟩,⟨6,7,true⟩,⟨7,0,false⟩,⟨0,5,true⟩,⟨5,4,false⟩,⟨4,23,true⟩,⟨9,11,true⟩,⟨11,1,false⟩,⟨12,14,true⟩,⟨14,1,false⟩,⟨15,17,true⟩,⟨17,1,false⟩,⟨1,20,true⟩,⟨20,18,false⟩,⟨18,24,true⟩,⟨23,21,false⟩,⟨21,24,true⟩]⟩⟩

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C115.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C115.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 992, 992, 0, 0, 0, 0, 0, 0, 0, 536] := orderCheck_sound (by decide +kernel)
  let core : StrictOrder 10 firstEntry.rows := orderCheck_sound (by decide +kernel)
  have first := firstEntry.sound (by decide +kernel) core
  have whole := (cover_iff_certified_beat_deletion target core 2 0
    (by decide +kernel) (by decide +kernel) 1 2).mpr first
  exact reject_shallow_five_target ord target (by decide +kernel) whole actual

#print axioms excluded

end Case115

namespace Case116

def tips : Fin 6 → Fin 11 := ![4, 5, 6, 7, 8, 9]

private def rectangles : Fin 6 → Fin 6 → CocycleRectangle := ![
  ![⟨0,0,[]⟩, ⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 960, 0, 960, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 64, 0, 64, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C116.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C116.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 2040, 1984, 960, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_checked_rectangles target tips rectangles (by decide +kernel)) actual

#print axioms excluded

end Case116

namespace Case117

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C117.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C117.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 1008, 768, 0, 0, 0, 0, 0, 0, 0, 520] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [508, 504, 0, 0, 0, 0, 0, 0, 0, 260] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case117

namespace Case118

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4, 11] [([0],4), ([1],11), ([0, 4],11), ([0, 1, 4, 11],4), ([0, 1, 4, 11],0)],
  piece 12 [0, 2, 5] [([0],5), ([2],5), ([0, 2, 5],0)],
  piece 12 [0, 2, 6] [([0],6), ([2],6), ([0, 2, 6],0)],
  piece 12 [0, 1, 2, 7, 8, 11] [([0],7), ([1],11), ([0, 7],2), ([0, 2, 7],8), ([0, 2, 7, 8],11), ([0, 1, 2, 7, 8, 11],4), ([0, 1, 2, 7, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([0],3), ([2],10), ([0, 3],1), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],4), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C118.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C118.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case118

namespace Case119

private def charts : List CategoricalPiece := [
  piece 12 [0, 2, 4] [([0],4), ([2],4), ([0, 2, 4],0)],
  piece 12 [0, 2, 5] [([0],5), ([2],5), ([0, 2, 5],0)],
  piece 12 [0, 1, 2, 6, 7, 11] [([0],6), ([1],11), ([0, 6],2), ([0, 2, 6],7), ([0, 2, 6, 7],11), ([0, 1, 2, 6, 7, 11],10), ([0, 1, 2, 6, 7, 11],0)],
  piece 12 [1, 2, 8, 11] [([1],11), ([2],8), ([2, 8],11), ([1, 2, 8, 11],10), ([1, 2, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([0],3), ([2],10), ([0, 3],1), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],10), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C119.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C119.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case119

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
