module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases04

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case040

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C040.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C040.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 960, 768, 0, 0, 0, 0, 0, 0, 0, 760] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [508, 480, 0, 0, 0, 0, 0, 0, 0, 380] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![2, 3, 4, 5, 6, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case040

namespace Case041

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C041.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C041.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 2040, 1920, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [504, 1016, 960, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 3 9
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case041

namespace Case042

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C042.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C042.mark) 7 2 5 2) : False := by
  let parent : StrictOrder 11 [2040, 1928, 2032, 1536, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let standard : StrictOrder 11 oneMiddleFirstEntry16.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent standard ![10, 8, 9, 7, 4, 5, 6, 2, 3, 0, 1] (by decide +kernel) (by decide +kernel)
  have coversParent := (oneMiddleFirstCover16 standard).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have coversFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) OneMiddleBank.C042.mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr coversParent
  exact reject_shallow_five_source ord coversFull actual

#print axioms excluded

end Case042

namespace Case043

private def firstEntry : FirstBeatCoverEntry :=
  ⟨[508, 480, 0, 0, 0, 0, 0, 0, 0, 316], ⟨[5, 9, 17, 33, 34, 65, 129, 257, 516],[⟨1,10,true⟩,⟨4,5,true⟩,⟨5,0,false⟩,⟨6,7,true⟩,⟨7,0,false⟩,⟨10,8,false⟩,⟨8,9,true⟩,⟨9,0,false⟩,⟨11,12,true⟩,⟨12,0,false⟩,⟨14,15,true⟩,⟨15,0,false⟩,⟨17,18,true⟩,⟨18,0,false⟩,⟨0,3,true⟩,⟨3,2,false⟩,⟨2,21,true⟩,⟨20,21,true⟩]⟩, ⟨[5, 9, 66, 130, 258, 520, 528, 544, 768],[⟨2,3,true⟩,⟨3,0,false⟩,⟨0,5,true⟩,⟨5,4,false⟩,⟨4,22,true⟩,⟨6,23,true⟩,⟨8,24,true⟩,⟨11,13,true⟩,⟨13,1,false⟩,⟨14,16,true⟩,⟨16,1,false⟩,⟨1,19,true⟩,⟨19,17,false⟩,⟨17,25,true⟩,⟨22,20,false⟩,⟨23,20,false⟩,⟨24,20,false⟩,⟨20,25,true⟩]⟩⟩

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C043.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C043.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 960, 896, 0, 0, 0, 0, 0, 0, 0, 632] := orderCheck_sound (by decide +kernel)
  let core : StrictOrder 10 firstEntry.rows := orderCheck_sound (by decide +kernel)
  have first := firstEntry.sound (by decide +kernel) core
  have whole := (cover_iff_certified_beat_deletion target core 2 0
    (by decide +kernel) (by decide +kernel) 1 2).mpr first
  exact reject_shallow_five_target ord target (by decide +kernel) whole actual

#print axioms excluded

end Case043

namespace Case044

def tips : Fin 6 → Fin 11 := ![4, 5, 6, 7, 8, 9]

private def rectangles : Fin 6 → Fin 6 → CocycleRectangle := ![
  ![⟨0,0,[]⟩, ⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C044.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C044.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 2040, 1920, 768, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_checked_rectangles target tips rectangles (by decide +kernel)) actual

#print axioms excluded

end Case044

namespace Case045

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C045.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C045.mark) 7 2 5 2) : False := by
  let parent : StrictOrder 11 [2040, 1928, 2032, 1792, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let standard : StrictOrder 11 oneMiddleFirstEntry26.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent standard ![10, 8, 9, 7, 4, 5, 6, 3, 0, 1, 2] (by decide +kernel) (by decide +kernel)
  have coversParent := (oneMiddleFirstCover26 standard).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have coversFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) OneMiddleBank.C045.mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr coversParent
  exact reject_shallow_five_source ord coversFull actual

#print axioms excluded

end Case045

namespace Case046

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 2, 3, 6, 10] [([1],6), ([2],0), ([1, 6],0), ([0, 1, 2, 6],3), ([0, 1, 2, 3, 6],10), ([0, 1, 2, 3, 6, 10],3), ([0, 1, 2, 3, 6, 10],0)],
  piece 11 [0, 1, 2, 4, 7, 10] [([1],7), ([2],0), ([1, 7],0), ([0, 1, 2, 7],4), ([0, 1, 2, 4, 7],10), ([0, 1, 2, 4, 7, 10],3), ([0, 1, 2, 4, 7, 10],0)],
  piece 11 [0, 1, 2, 5, 8, 10] [([1],8), ([2],0), ([1, 8],0), ([0, 1, 2, 8],5), ([0, 1, 2, 5, 8],10), ([0, 1, 2, 5, 8, 10],3), ([0, 1, 2, 5, 8, 10],0)],
  piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C046.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C046.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 960, 960, 0, 0, 0, 0, 0, 0, 0, 568] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case046

namespace Case047

def tips : Fin 6 → Fin 11 := ![4, 5, 6, 7, 8, 9]

private def rectangles : Fin 6 → Fin 6 → CocycleRectangle := ![
  ![⟨0,0,[]⟩, ⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C047.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C047.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 2040, 1920, 896, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_checked_rectangles target tips rectangles (by decide +kernel)) actual

#print axioms excluded

end Case047

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
