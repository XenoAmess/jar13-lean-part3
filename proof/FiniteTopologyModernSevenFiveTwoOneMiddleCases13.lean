module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases10
public import FiniteTopologyModernSevenSingleMiddleCases11

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case104

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  piece 12 [0, 1, 2, 5, 6] [([1],5), ([2],6), ([1, 5],0), ([0, 1, 5],6), ([0, 1, 2, 5, 6],0)],
  piece 12 [0, 1, 2, 3, 7, 11] [([1],3), ([2],11), ([1, 3],0), ([0, 1, 3],11), ([7],11), ([0, 1, 2, 3, 7, 11],0)],
  piece 12 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C104.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C104.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case104

namespace Case105

def tips : Fin 6 → Fin 11 := ![5, 6, 7, 8, 9, 10]

private def rectangles : Fin 6 → Fin 6 → CocycleRectangle := ![
  ![⟨0,0,[]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[512, 512, 0, 512, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[512, 512, 0, 512, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C105.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C105.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [2040, 920, 2016, 896, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_checked_rectangles target tips rectangles (by decide +kernel)) actual

#print axioms excluded

end Case105

namespace Case106

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C106.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C106.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 992, 768, 0, 0, 0, 0, 0, 0, 0, 760] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [508, 496, 0, 0, 0, 0, 0, 0, 0, 380] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![2, 3, 4, 5, 6, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case106

namespace Case107

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C107.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C107.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 2040, 1984, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [504, 1016, 992, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 3 9
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case107

namespace Case108

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C108.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C108.mark) 7 2 5 2) : False := by
  let parent : StrictOrder 11 [2040, 1992, 2032, 1536, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let standard : StrictOrder 11 oneMiddleFirstEntry17.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent standard ![10, 8, 9, 7, 5, 6, 2, 3, 4, 0, 1] (by decide +kernel) (by decide +kernel)
  have coversParent := (oneMiddleFirstCover17 standard).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have coversFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) OneMiddleBank.C108.mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr coversParent
  exact reject_shallow_five_source ord coversFull actual

#print axioms excluded

end Case108

namespace Case109

private def firstEntry : FirstBeatCoverEntry :=
  ⟨[508, 496, 0, 0, 0, 0, 0, 0, 0, 316], ⟨[5, 9, 17, 18, 33, 65, 129, 257, 544],[⟨1,8,true⟩,⟨2,3,true⟩,⟨3,0,false⟩,⟨4,5,true⟩,⟨5,0,false⟩,⟨8,6,false⟩,⟨6,7,true⟩,⟨7,0,false⟩,⟨12,13,true⟩,⟨13,0,false⟩,⟨15,16,true⟩,⟨16,0,false⟩,⟨18,19,true⟩,⟨19,0,false⟩,⟨0,10,true⟩,⟨10,9,false⟩,⟨9,25,true⟩,⟨21,25,true⟩]⟩, ⟨[5, 34, 66, 130, 258, 516, 520, 528, 768],[⟨0,3,true⟩,⟨3,2,false⟩,⟨2,22,true⟩,⟨4,23,true⟩,⟨6,24,true⟩,⟨9,11,true⟩,⟨11,1,false⟩,⟨12,14,true⟩,⟨14,1,false⟩,⟨15,17,true⟩,⟨17,1,false⟩,⟨1,20,true⟩,⟨20,18,false⟩,⟨18,26,true⟩,⟨22,21,false⟩,⟨23,21,false⟩,⟨24,21,false⟩,⟨21,26,true⟩]⟩⟩

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C109.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C109.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 992, 896, 0, 0, 0, 0, 0, 0, 0, 632] := orderCheck_sound (by decide +kernel)
  let core : StrictOrder 10 firstEntry.rows := orderCheck_sound (by decide +kernel)
  have first := firstEntry.sound (by decide +kernel) core
  have whole := (cover_iff_certified_beat_deletion target core 2 0
    (by decide +kernel) (by decide +kernel) 1 2).mpr first
  exact reject_shallow_five_target ord target (by decide +kernel) whole actual

#print axioms excluded

end Case109

namespace Case110

def tips : Fin 6 → Fin 11 := ![4, 5, 6, 7, 8, 9]

private def rectangles : Fin 6 → Fin 6 → CocycleRectangle := ![
  ![⟨0,0,[]⟩, ⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C110.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C110.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 2040, 1984, 768, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_checked_rectangles target tips rectangles (by decide +kernel)) actual

#print axioms excluded

end Case110

namespace Case111

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C111.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C111.mark) 7 2 5 2) : False := by
  let parent : StrictOrder 11 [2040, 1992, 2032, 1792, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let standard : StrictOrder 11 oneMiddleFirstEntry27.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent standard ![10, 8, 9, 7, 5, 6, 3, 4, 0, 1, 2] (by decide +kernel) (by decide +kernel)
  have coversParent := (oneMiddleFirstCover27 standard).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have coversFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) OneMiddleBank.C111.mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr coversParent
  exact reject_shallow_five_source ord coversFull actual

#print axioms excluded

end Case111

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
