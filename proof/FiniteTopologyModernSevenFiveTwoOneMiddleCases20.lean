module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases16

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case160

private def firstEntry : FirstBeatCoverEntry :=
  ⟨[496, 508, 0, 0, 0, 0, 0, 0, 0, 316], ⟨[6, 10, 17, 18, 33, 65, 129, 257, 544],[⟨2,3,true⟩,⟨3,1,false⟩,⟨4,5,true⟩,⟨5,1,false⟩,⟨1,8,true⟩,⟨8,6,false⟩,⟨6,7,true⟩,⟨7,0,false⟩,⟨12,13,true⟩,⟨13,0,false⟩,⟨15,16,true⟩,⟨16,0,false⟩,⟨18,19,true⟩,⟨19,0,false⟩,⟨0,10,true⟩,⟨10,9,false⟩,⟨9,25,true⟩,⟨21,25,true⟩]⟩, ⟨[17, 34, 66, 130, 258, 516, 520, 528, 768],[⟨0,7,true⟩,⟨2,22,true⟩,⟨4,23,true⟩,⟨7,6,false⟩,⟨6,24,true⟩,⟨9,11,true⟩,⟨11,1,false⟩,⟨12,14,true⟩,⟨14,1,false⟩,⟨15,17,true⟩,⟨17,1,false⟩,⟨1,20,true⟩,⟨20,18,false⟩,⟨18,26,true⟩,⟨22,21,false⟩,⟨23,21,false⟩,⟨24,21,false⟩,⟨21,26,true⟩]⟩⟩

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C160.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C160.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [996, 1016, 896, 0, 0, 0, 0, 0, 0, 0, 632] := orderCheck_sound (by decide +kernel)
  let core : StrictOrder 10 firstEntry.rows := orderCheck_sound (by decide +kernel)
  have first := firstEntry.sound (by decide +kernel) core
  have whole := (cover_iff_certified_beat_deletion target core 2 0
    (by decide +kernel) (by decide +kernel) 1 2).mpr first
  exact reject_shallow_five_target ord target (by decide +kernel) whole actual

#print axioms excluded

end Case160

namespace Case161

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C161.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C161.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 1008, 896, 0, 0, 0, 0, 0, 0, 0, 616] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [508, 504, 0, 0, 0, 0, 0, 0, 0, 308] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case161

namespace Case162

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 2, 4, 5] [([1],4), ([2],5), ([1, 4],0), ([0, 1, 4],5), ([0, 1, 2, 4, 5],0)],
  piece 12 [0, 1, 2, 6] [([0],6), ([1],6), ([2],6), ([0, 1, 2, 6],0)],
  piece 12 [0, 1, 2, 7] [([0],7), ([1],7), ([2],7), ([0, 1, 2, 7],0)],
  piece 12 [0, 1, 2, 3, 8, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([8],11), ([0, 1, 2, 3, 8, 11],8), ([0, 1, 2, 3, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C162.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C162.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case162

namespace Case163

def tips : Fin 6 → Fin 11 := ![4, 5, 6, 7, 8, 9]

private def rectangles : Fin 6 → Fin 6 → CocycleRectangle := ![
  ![⟨0,0,[]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C163.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C163.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 1992, 2032, 768, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_checked_rectangles target tips rectangles (by decide +kernel)) actual

#print axioms excluded

end Case163

namespace Case164

def tips : Fin 6 → Fin 11 := ![5, 6, 7, 8, 9, 10]

private def rectangles : Fin 6 → Fin 6 → CocycleRectangle := ![
  ![⟨0,0,[]⟩, ⟨1,2,[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨1,2,[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨1,2,[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨1,2,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨1,2,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨1,2,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨1,2,[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C164.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C164.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [984, 2024, 2032, 768, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_checked_rectangles target tips rectangles (by decide +kernel)) actual

#print axioms excluded

end Case164

namespace Case165

def tips : Fin 6 → Fin 11 := ![5, 6, 7, 8, 9, 10]

private def rectangles : Fin 6 → Fin 6 → CocycleRectangle := ![
  ![⟨0,0,[]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 768, 0, 768, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[512, 512, 0, 512, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[512, 512, 0, 512, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C165.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C165.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [2040, 984, 2016, 768, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_checked_rectangles target tips rectangles (by decide +kernel)) actual

#print axioms excluded

end Case165

namespace Case166

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 2, 4, 5, 11] [([0],11), ([1],4), ([2],5), ([1, 4],11), ([2, 5],11), ([0, 1, 2, 4, 5, 11],0)],
  piece 12 [0, 1, 2, 6, 11] [([0],11), ([1],6), ([2],6), ([1, 2, 6],11), ([0, 1, 2, 6, 11],0)],
  piece 12 [0, 1, 2, 3, 7] [([0],3), ([1],3), ([2],7), ([0, 1, 3],7), ([0, 1, 2, 3, 7],0)],
  piece 12 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([1],3), ([2],10), ([1, 3],0), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C166.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C166.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case166

namespace Case167

private def firstEntry : FirstBeatCoverEntry :=
  ⟨[496, 508, 0, 0, 0, 0, 0, 0, 0, 284], ⟨[6, 10, 17, 18, 33, 65, 129, 257, 516],[⟨4,5,true⟩,⟨5,1,false⟩,⟨9,10,true⟩,⟨10,0,false⟩,⟨12,13,true⟩,⟨13,0,false⟩,⟨15,16,true⟩,⟨16,0,false⟩,⟨18,19,true⟩,⟨19,0,false⟩,⟨0,7,true⟩,⟨7,6,false⟩,⟨6,8,true⟩,⟨8,1,false⟩,⟨1,3,true⟩,⟨3,2,false⟩,⟨2,22,true⟩,⟨21,22,true⟩]⟩, ⟨[6, 17, 34, 66, 130, 258, 520, 528, 768],[⟨0,7,true⟩,⟨2,3,true⟩,⟨3,1,false⟩,⟨4,23,true⟩,⟨7,6,false⟩,⟨6,24,true⟩,⟨9,11,true⟩,⟨11,1,false⟩,⟨12,14,true⟩,⟨14,1,false⟩,⟨15,17,true⟩,⟨17,1,false⟩,⟨1,20,true⟩,⟨20,18,false⟩,⟨18,25,true⟩,⟨23,21,false⟩,⟨24,21,false⟩,⟨21,25,true⟩]⟩⟩

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C167.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C167.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [996, 1016, 960, 0, 0, 0, 0, 0, 0, 0, 568] := orderCheck_sound (by decide +kernel)
  let core : StrictOrder 10 firstEntry.rows := orderCheck_sound (by decide +kernel)
  have first := firstEntry.sound (by decide +kernel) core
  have whole := (cover_iff_certified_beat_deletion target core 2 0
    (by decide +kernel) (by decide +kernel) 1 2).mpr first
  exact reject_shallow_five_target ord target (by decide +kernel) whole actual

#print axioms excluded

end Case167

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
