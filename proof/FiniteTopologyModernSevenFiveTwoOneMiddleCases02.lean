module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases01
public import FiniteTopologyModernSevenSingleMiddleCases02

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case016

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 2, 4, 7] [([1],4), ([2],7), ([1, 4],0), ([0, 1, 4],7), ([0, 1, 2, 4, 7],0)],
  piece 11 [0, 1, 2, 5, 8] [([1],5), ([2],8), ([1, 5],0), ([0, 1, 5],8), ([0, 1, 2, 5, 8],0)],
  piece 11 [0, 1, 2, 6, 10] [([0],6), ([2],10), ([0, 6],1), ([0, 1, 6],10), ([0, 1, 2, 6, 10],1), ([0, 1, 2, 6, 10],3), ([0, 1, 2, 6, 10],0)],
  piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C016.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C016.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 1656, 1920, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case016

namespace Case017

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 2, 4, 7] [([1],4), ([2],7), ([1, 4],0), ([0, 1, 4],7), ([0, 1, 2, 4, 7],0)],
  piece 11 [0, 1, 2, 5, 8] [([0],5), ([2],8), ([0, 5],1), ([0, 1, 5],8), ([0, 1, 2, 5, 8],1), ([0, 1, 2, 5, 8],3), ([0, 1, 2, 5, 8],0)],
  piece 11 [0, 1, 2, 6, 10] [([0],6), ([2],10), ([0, 6],1), ([0, 1, 6],10), ([0, 1, 2, 6, 10],1), ([0, 1, 2, 6, 10],3), ([0, 1, 2, 6, 10],0)],
  piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C017.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C017.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [760, 1912, 1920, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case017

namespace Case018

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 2, 4, 5] [([1],4), ([2],5), ([1, 4],0), ([0, 1, 4],5), ([0, 1, 2, 4, 5],0)],
  piece 12 [0, 2, 6] [([0],6), ([2],6), ([0, 2, 6],0)],
  piece 12 [0, 2, 7] [([0],7), ([2],7), ([0, 2, 7],0)],
  piece 12 [0, 2, 8] [([0],8), ([2],8), ([0, 2, 8],0)],
  piece 12 [0, 1, 2, 3, 9, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([9],11), ([0, 1, 2, 3, 9, 11],9), ([0, 1, 2, 3, 9, 11],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C018.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C018.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case018

namespace Case019

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  piece 12 [0, 2, 5] [([0],5), ([2],5), ([0, 2, 5],0)],
  piece 12 [0, 2, 6] [([0],6), ([2],6), ([0, 2, 6],0)],
  piece 12 [0, 1, 2, 7, 8] [([0],7), ([1],8), ([0, 7],2), ([0, 2, 7],8), ([0, 1, 2, 7, 8],1), ([0, 1, 2, 7, 8],3), ([0, 1, 2, 7, 8],0)],
  piece 12 [0, 1, 2, 3, 9, 11] [([1],3), ([2],11), ([1, 3],0), ([0, 1, 3],11), ([9],11), ([0, 1, 2, 3, 9, 11],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C019.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C019.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case019

namespace Case020

private def charts : List CategoricalPiece := [
  piece 12 [0, 2, 4] [([0],4), ([2],4), ([0, 2, 4],0)],
  piece 12 [0, 2, 5] [([0],5), ([2],5), ([0, 2, 5],0)],
  piece 12 [0, 2, 6] [([0],6), ([2],6), ([0, 2, 6],0)],
  piece 12 [0, 1, 2, 7, 8] [([0],7), ([1],8), ([0, 7],2), ([0, 2, 7],8), ([0, 1, 2, 7, 8],1), ([0, 1, 2, 7, 8],3), ([0, 1, 2, 7, 8],0)],
  piece 12 [0, 1, 2, 3, 9, 11] [([0],3), ([2],11), ([0, 3],1), ([0, 1, 3],11), ([9],11), ([0, 1, 2, 3, 9, 11],9), ([0, 1, 2, 3, 9, 11],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C020.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C020.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case020

namespace Case021

private def charts : List CategoricalPiece := [
  piece 12 [0, 2, 4] [([0],4), ([2],4), ([0, 2, 4],0)],
  piece 12 [0, 2, 5] [([0],5), ([2],5), ([0, 2, 5],0)],
  piece 12 [0, 1, 2, 6, 7] [([0],6), ([1],7), ([0, 6],2), ([0, 2, 6],7), ([0, 1, 2, 6, 7],1), ([0, 1, 2, 6, 7],3), ([0, 1, 2, 6, 7],0)],
  piece 12 [1, 2, 8] [([1],8), ([2],8), ([1, 2, 8],1), ([1, 2, 8],3), ([1, 2, 8],0)],
  piece 12 [0, 1, 2, 3, 9, 11] [([1],3), ([2],11), ([1, 3],0), ([0, 1, 3],11), ([9],11), ([0, 1, 2, 3, 9, 11],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C021.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C021.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case021

namespace Case022

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 2, 4, 7] [([1],4), ([2],7), ([1, 4],0), ([0, 1, 4],7), ([0, 1, 2, 4, 7],0)],
  piece 11 [0, 1, 2, 5, 8] [([1],5), ([2],8), ([1, 5],0), ([0, 1, 5],8), ([0, 1, 2, 5, 8],0)],
  piece 11 [0, 1, 2, 6, 10] [([1],6), ([2],10), ([1, 6],0), ([0, 1, 6],10), ([0, 1, 2, 6, 10],0)],
  piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C022.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C022.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [2040, 632, 1920, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case022

namespace Case023

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  piece 12 [0, 1, 2, 5, 6] [([1],5), ([2],6), ([1, 5],0), ([0, 1, 5],6), ([0, 1, 2, 5, 6],0)],
  piece 12 [0, 2, 7] [([0],7), ([2],7), ([0, 2, 7],0)],
  piece 12 [0, 2, 8] [([0],8), ([2],8), ([0, 2, 8],0)],
  piece 12 [0, 1, 2, 3, 9, 11] [([1],3), ([2],11), ([1, 3],0), ([0, 1, 3],11), ([9],11), ([0, 1, 2, 3, 9, 11],0)],
  piece 12 [0, 1, 2, 3, 10] [([0],3), ([1],3), ([2],10), ([0, 1, 3],10), ([0, 1, 2, 3, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C023.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C023.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case023

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
