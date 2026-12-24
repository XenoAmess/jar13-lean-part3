module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases00
public import FiniteTopologyModernSevenSingleMiddleCases01

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case008

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C008.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C008.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 896, 768, 0, 0, 0, 0, 0, 0, 0, 760] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [508, 448, 0, 0, 0, 0, 0, 0, 0, 380] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![2, 3, 4, 5, 6, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case008

namespace Case009

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C009.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C009.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 2040, 1792, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [504, 1016, 896, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 3 9
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case009

namespace Case010

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C010.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C010.mark) 7 2 5 2) : False := by
  let parent : StrictOrder 11 [2040, 1800, 2032, 1536, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let standard : StrictOrder 11 oneMiddleFirstEntry15.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent standard ![10, 8, 9, 7, 3, 4, 5, 6, 2, 0, 1] (by decide +kernel) (by decide +kernel)
  have coversParent := (oneMiddleFirstCover15 standard).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have coversFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) OneMiddleBank.C010.mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr coversParent
  exact reject_shallow_five_source ord coversFull actual

#print axioms excluded

end Case010

namespace Case011

private def firstEntry : FirstBeatCoverEntry :=
  ⟨[508, 448, 0, 0, 0, 0, 0, 0, 0, 316], ⟨[5, 9, 17, 33, 65, 66, 129, 257, 516],[⟨1,12,true⟩,⟨4,5,true⟩,⟨5,0,false⟩,⟨6,7,true⟩,⟨7,0,false⟩,⟨8,9,true⟩,⟨9,0,false⟩,⟨12,10,false⟩,⟨10,11,true⟩,⟨11,0,false⟩,⟨13,14,true⟩,⟨14,0,false⟩,⟨16,17,true⟩,⟨17,0,false⟩,⟨0,3,true⟩,⟨3,2,false⟩,⟨2,20,true⟩,⟨19,20,true⟩]⟩, ⟨[5, 9, 65, 130, 258, 520, 528, 544, 768],[⟨2,3,true⟩,⟨3,0,false⟩,⟨6,22,true⟩,⟨8,23,true⟩,⟨10,11,true⟩,⟨11,0,false⟩,⟨0,5,true⟩,⟨5,4,false⟩,⟨4,21,true⟩,⟨13,15,true⟩,⟨15,1,false⟩,⟨1,18,true⟩,⟨18,16,false⟩,⟨16,24,true⟩,⟨21,19,false⟩,⟨22,19,false⟩,⟨23,19,false⟩,⟨19,24,true⟩]⟩⟩

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C011.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C011.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 896, 896, 0, 0, 0, 0, 0, 0, 0, 632] := orderCheck_sound (by decide +kernel)
  let core : StrictOrder 10 firstEntry.rows := orderCheck_sound (by decide +kernel)
  have first := firstEntry.sound (by decide +kernel) core
  have whole := (cover_iff_certified_beat_deletion target core 2 0
    (by decide +kernel) (by decide +kernel) 1 2).mpr first
  exact reject_shallow_five_target ord target (by decide +kernel) whole actual

#print axioms excluded

end Case011

namespace Case012

def tips : Fin 6 → Fin 11 := ![4, 5, 6, 7, 8, 9]

private def rectangles : Fin 6 → Fin 6 → CocycleRectangle := ![
  ![⟨0,0,[]⟩, ⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C012.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C012.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 2040, 1792, 768, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_checked_rectangles target tips rectangles (by decide +kernel)) actual

#print axioms excluded

end Case012

namespace Case013

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 3, 6, 10] [([0],3), ([1],6), ([0, 3],10), ([1, 6],10), ([0, 1, 3, 6, 10],3), ([0, 1, 3, 6, 10],0)],
  piece 11 [0, 1, 4, 7, 10] [([0],4), ([1],7), ([0, 4],10), ([1, 7],10), ([0, 1, 4, 7, 10],3), ([0, 1, 4, 7, 10],0)],
  piece 11 [0, 1, 2, 5, 8, 10] [([1],8), ([2],0), ([1, 8],0), ([0, 1, 2, 8],5), ([0, 1, 2, 5, 8],10), ([0, 1, 2, 5, 8, 10],3), ([0, 1, 2, 5, 8, 10],0)],
  piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C013.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C013.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [828, 960, 768, 0, 0, 0, 0, 0, 0, 0, 760] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case013

namespace Case014

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 2, 4, 5, 11] [([0],11), ([1],4), ([2],5), ([1, 4],11), ([2, 5],11), ([0, 1, 2, 4, 5, 11],0)],
  piece 12 [0, 2, 6, 11] [([0],11), ([2],6), ([2, 6],11), ([0, 2, 6, 11],0)],
  piece 12 [0, 2, 7, 11] [([0],11), ([2],7), ([2, 7],11), ([0, 2, 7, 11],0)],
  piece 12 [0, 2, 8, 11] [([0],11), ([2],8), ([2, 8],11), ([0, 2, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([1],3), ([2],10), ([1, 3],0), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C014.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C014.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case014

namespace Case015

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 3, 6, 10] [([1],6), ([1, 6],0), ([0, 1, 6],3), ([0, 1, 3, 6],10), ([0, 1, 3, 6, 10],3), ([0, 1, 3, 6, 10],0)],
  piece 11 [0, 1, 4, 7, 10] [([1],7), ([1, 7],0), ([0, 1, 7],4), ([0, 1, 4, 7],10), ([0, 1, 4, 7, 10],3), ([0, 1, 4, 7, 10],0)],
  piece 11 [0, 1, 2, 5, 8, 10] [([1],8), ([2],0), ([1, 8],0), ([0, 1, 2, 8],5), ([0, 1, 2, 5, 8],10), ([0, 1, 2, 5, 8, 10],3), ([0, 1, 2, 5, 8, 10],0)],
  piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C015.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C015.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 960, 768, 0, 0, 0, 0, 0, 0, 0, 568] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case015

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
