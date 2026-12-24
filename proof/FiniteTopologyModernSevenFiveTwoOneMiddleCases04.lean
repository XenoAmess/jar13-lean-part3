module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases03

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case032

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  piece 12 [0, 1, 5] [([0],5), ([1],5), ([0, 1, 5],0)],
  piece 12 [0, 1, 2, 6, 7] [([1],6), ([2],7), ([1, 6],0), ([0, 1, 6],7), ([0, 1, 2, 6, 7],0)],
  piece 12 [0, 1, 2, 8] [([0],8), ([1],8), ([2],8), ([0, 1, 2, 8],0)],
  piece 12 [0, 1, 2, 3, 9, 11] [([1],3), ([2],11), ([1, 3],0), ([0, 1, 3],11), ([9],11), ([0, 1, 2, 3, 9, 11],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C032.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C032.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case032

namespace Case033

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C033.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C033.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [2040, 792, 2016, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  apply rejects_clique_survivor ord target (by decide +kernel) ?_ actual
  intro cover0
  let order1 : StrictOrder 10 [1016, 392, 1008, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  have cover1 := (cover_iff_certified_beat_deletion target order1 3 9
    (by decide +kernel) (by decide +kernel) 0 5).mp cover0
  exact no_five_cover_of_six_clique order1 ![4, 5, 6, 7, 8, 9] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cover1

#print axioms excluded

end Case033

namespace Case034

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 3, 6, 10] [([0],3), ([1],6), ([0, 3],10), ([1, 6],10), ([0, 1, 3, 6, 10],3), ([0, 1, 3, 6, 10],0)],
  piece 11 [0, 1, 2, 4, 7, 10] [([1],7), ([2],0), ([1, 7],0), ([0, 1, 2, 7],4), ([0, 1, 2, 4, 7],10), ([0, 1, 2, 4, 7, 10],3), ([0, 1, 2, 4, 7, 10],0)],
  piece 11 [0, 1, 2, 5, 8, 10] [([1],8), ([2],0), ([1, 8],0), ([0, 1, 2, 8],5), ([0, 1, 2, 5, 8],10), ([0, 1, 2, 5, 8, 10],3), ([0, 1, 2, 5, 8, 10],0)],
  piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C034.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C034.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [956, 960, 896, 0, 0, 0, 0, 0, 0, 0, 632] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case034

namespace Case035

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 3, 6, 10] [([1],6), ([1, 6],0), ([0, 1, 6],3), ([0, 1, 3, 6],10), ([0, 1, 3, 6, 10],3), ([0, 1, 3, 6, 10],0)],
  piece 11 [0, 1, 2, 4, 7, 10] [([1],7), ([2],0), ([1, 7],0), ([0, 1, 2, 7],4), ([0, 1, 2, 4, 7],10), ([0, 1, 2, 4, 7, 10],3), ([0, 1, 2, 4, 7, 10],0)],
  piece 11 [0, 1, 2, 5, 8, 10] [([1],8), ([2],0), ([1, 8],0), ([0, 1, 2, 8],5), ([0, 1, 2, 5, 8],10), ([0, 1, 2, 5, 8, 10],3), ([0, 1, 2, 5, 8, 10],0)],
  piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C035.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C035.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1020, 960, 896, 0, 0, 0, 0, 0, 0, 0, 568] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case035

namespace Case036

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  piece 12 [0, 1, 5] [([0],5), ([1],5), ([0, 1, 5],0)],
  piece 12 [0, 1, 2, 6, 7] [([1],6), ([2],7), ([1, 6],0), ([0, 1, 6],7), ([0, 1, 2, 6, 7],0)],
  piece 12 [0, 1, 2, 3, 8, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([8],11), ([0, 1, 2, 3, 8, 11],8), ([0, 1, 2, 3, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C036.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C036.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case036

namespace Case037

def tips : Fin 6 → Fin 11 := ![4, 5, 6, 8, 9, 10]

private def rectangles : Fin 6 → Fin 6 → CocycleRectangle := ![
  ![⟨0,0,[]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[512, 512, 0, 512, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[512, 512, 0, 512, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C037.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C037.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1912, 904, 2032, 768, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_checked_rectangles target tips rectangles (by decide +kernel)) actual

#print axioms excluded

end Case037

namespace Case038

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  piece 12 [0, 1, 5] [([0],5), ([1],5), ([0, 1, 5],0)],
  piece 12 [0, 1, 2, 6, 7] [([1],6), ([2],7), ([1, 6],0), ([0, 1, 6],7), ([0, 1, 2, 6, 7],0)],
  piece 12 [0, 1, 2, 3, 8, 11] [([1],3), ([2],11), ([1, 3],0), ([0, 1, 3],11), ([8],11), ([0, 1, 2, 3, 8, 11],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C038.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C038.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case038

namespace Case039

def tips : Fin 6 → Fin 11 := ![5, 6, 7, 8, 9, 10]

private def rectangles : Fin 6 → Fin 6 → CocycleRectangle := ![
  ![⟨0,0,[]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩, ⟨0,2,[512, 512, 0, 512, 0, 0, 0, 0, 0, 0, 0]⟩],
  ![⟨0,2,[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[256, 256, 0, 256, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,2,[512, 512, 0, 512, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0,0,[]⟩]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C039.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C039.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [2040, 792, 2016, 768, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact rejects_clique_survivor ord target (by decide +kernel)
    (no_five_cover_of_checked_rectangles target tips rectangles (by decide +kernel)) actual

#print axioms excluded

end Case039

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
