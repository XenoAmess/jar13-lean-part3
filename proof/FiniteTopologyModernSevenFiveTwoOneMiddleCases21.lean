module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases16
public import FiniteTopologyModernSevenSingleMiddleCases17

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case168

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C168.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C168.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 1008, 960, 0, 0, 0, 0, 0, 0, 0, 552] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [508, 504, 0, 0, 0, 0, 0, 0, 0, 276] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case168

namespace Case169

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 2, 4, 5] [([1],4), ([2],5), ([1, 4],0), ([0, 1, 4],5), ([0, 1, 2, 4, 5],0)],
  piece 12 [0, 1, 2, 6] [([0],6), ([1],6), ([2],6), ([0, 1, 2, 6],0)],
  piece 12 [0, 1, 2, 3, 7, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([7],11), ([0, 1, 2, 3, 7, 11],7), ([0, 1, 2, 3, 7, 11],0)],
  piece 12 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C169.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C169.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case169

namespace Case170

def tips : Fin 6 → Fin 11 := ![4, 5, 6, 7, 8, 9]

private def rectangles : Fin 6 → Fin 6 → CocycleRectangle := ![
  ![⟨0,0,[]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C170.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C170.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 1992, 2032, 896, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_checked_rectangles target tips rectangles (by decide +kernel)) actual

#print axioms excluded

end Case170

namespace Case171

def tips : Fin 6 → Fin 11 := ![5, 6, 7, 8, 9, 10]

private def rectangles : Fin 6 → Fin 6 → CocycleRectangle := ![
  ![⟨0,0,[]⟩, ⟨1,2,[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨1,2,[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨1,2,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨1,2,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨1,2,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨1,2,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨1,2,[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨1,2,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C171.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C171.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [984, 2024, 2032, 896, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_checked_rectangles target tips rectangles (by decide +kernel)) actual

#print axioms excluded

end Case171

namespace Case172

def tips : Fin 6 → Fin 11 := ![5, 6, 7, 8, 9, 10]

private def rectangles : Fin 6 → Fin 6 → CocycleRectangle := ![
  ![⟨0,0,[]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,1,[8, 896, 0, 896, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[512, 512, 0, 512, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 128, 0, 128, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[512, 512, 0, 512, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C172.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C172.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [2040, 984, 2016, 896, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_checked_rectangles target tips rectangles (by decide +kernel)) actual

#print axioms excluded

end Case172

namespace Case173

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 2, 4, 5, 11] [([0],11), ([1],4), ([2],5), ([1, 4],11), ([2, 5],11), ([0, 1, 2, 4, 5, 11],0)],
  piece 12 [0, 1, 2, 3, 6] [([0],3), ([1],3), ([2],6), ([0, 1, 3],6), ([0, 1, 2, 3, 6],0)],
  piece 12 [0, 1, 2, 3, 7] [([0],3), ([1],3), ([2],7), ([0, 1, 3],7), ([0, 1, 2, 3, 7],0)],
  piece 12 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([1],3), ([2],10), ([1, 3],0), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C173.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C173.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case173

namespace Case174

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C174.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C174.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 1008, 992, 0, 0, 0, 0, 0, 0, 0, 520] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [508, 504, 0, 0, 0, 0, 0, 0, 0, 260] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 2 0
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![3, 4, 5, 6, 7, 8] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case174

namespace Case175

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 2, 4, 5] [([1],4), ([2],5), ([1, 4],0), ([0, 1, 4],5), ([0, 1, 2, 4, 5],0)],
  piece 12 [0, 1, 2, 3, 6, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([6],11), ([0, 1, 2, 3, 6, 11],6), ([0, 1, 2, 3, 6, 11],0)],
  piece 12 [0, 1, 2, 3, 7] [([0],3), ([1],3), ([2],7), ([0, 1, 3],7), ([0, 1, 2, 3, 7],0)],
  piece 12 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C175.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C175.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case175

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
