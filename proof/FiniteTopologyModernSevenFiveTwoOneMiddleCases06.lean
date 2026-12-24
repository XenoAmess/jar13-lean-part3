module

public import FiniteTopologyModernSevenFiveTwoOneMiddleSupport
public import FiniteTopologyModernSevenSingleMiddleCases04
public import FiniteTopologyModernSevenSingleMiddleCases05

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 45000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame TwelveDeepSevenEndpoints

namespace Case048

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 3, 5, 10] [([0],3), ([1],5), ([0, 3],10), ([1, 5],10), ([0, 1, 3, 5, 10],3), ([0, 1, 3, 5, 10],0)],
  piece 11 [0, 1, 4, 6, 10] [([0],4), ([1],6), ([0, 4],10), ([1, 6],10), ([0, 1, 4, 6, 10],3), ([0, 1, 4, 6, 10],0)],
  piece 11 [0, 1, 2, 7, 8, 10] [([0],2), ([0, 2],8), ([0, 2, 8],1), ([0, 1, 2, 8],7), ([0, 1, 2, 7, 8],10), ([0, 1, 2, 7, 8, 10],3), ([0, 1, 2, 7, 8, 10],0)],
  piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C048.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C048.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [796, 992, 768, 0, 0, 0, 0, 0, 0, 0, 760] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case048

namespace Case049

private def charts : List CategoricalPiece := [
  piece 12 [0, 1, 4, 11] [([0],4), ([1],11), ([0, 4],11), ([0, 1, 4, 11],4), ([0, 1, 4, 11],0)],
  piece 12 [0, 1, 2, 5, 6, 11] [([1],11), ([2],6), ([2, 6],0), ([0, 2, 6],5), ([0, 2, 5, 6],11), ([0, 1, 2, 5, 6, 11],4), ([0, 1, 2, 5, 6, 11],0)],
  piece 12 [0, 2, 7] [([0],7), ([2],7), ([0, 2, 7],0)],
  piece 12 [0, 2, 8] [([0],8), ([2],8), ([0, 2, 8],0)],
  piece 12 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  piece 12 [0, 1, 2, 3, 10, 11] [([0],3), ([2],10), ([0, 3],1), ([0, 1, 3],11), ([2, 10],11), ([0, 1, 2, 3, 10, 11],4), ([0, 1, 2, 3, 10, 11],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C049.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C049.mark) 7 2 5 2) : False := by
  exact reject_small_source ord (checkCategoricalPieces_sound ord (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case049

namespace Case050

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 2, 4, 6] [([1],4), ([2],6), ([1, 4],0), ([0, 1, 4],6), ([0, 1, 2, 4, 6],0)],
  piece 11 [0, 1, 2, 5, 7] [([1],5), ([2],7), ([1, 5],0), ([0, 1, 5],7), ([0, 1, 2, 5, 7],0)],
  piece 11 [0, 1, 2, 8, 10] [([0],8), ([1],10), ([0, 8],2), ([0, 2, 8],10), ([0, 1, 2, 8, 10],1), ([0, 1, 2, 8, 10],3), ([0, 1, 2, 8, 10],0)],
  piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C050.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C050.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1016, 1592, 1984, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case050

namespace Case051

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 2, 4, 6] [([1],4), ([2],6), ([1, 4],0), ([0, 1, 4],6), ([0, 1, 2, 4, 6],0)],
  piece 11 [0, 1, 2, 5, 7] [([1],5), ([2],7), ([1, 5],0), ([0, 1, 5],7), ([0, 1, 2, 5, 7],0)],
  piece 11 [0, 1, 2, 8, 10] [([0],10), ([1],8), ([1, 8],2), ([1, 2, 8],10), ([0, 1, 2, 8, 10],0)],
  piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C051.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C051.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [1784, 824, 1984, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case051

namespace Case052

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 2, 4, 7] [([0],4), ([1],7), ([0, 4],2), ([0, 2, 4],7), ([0, 1, 2, 4, 7],1), ([0, 1, 2, 4, 7],3), ([0, 1, 2, 4, 7],0)],
  piece 11 [0, 1, 2, 5, 8] [([0],5), ([1],8), ([0, 5],2), ([0, 2, 5],8), ([0, 1, 2, 5, 8],1), ([0, 1, 2, 5, 8],3), ([0, 1, 2, 5, 8],0)],
  piece 11 [0, 1, 2, 6, 10] [([0],6), ([1],10), ([0, 6],2), ([0, 2, 6],10), ([0, 1, 2, 6, 10],1), ([0, 1, 2, 6, 10],3), ([0, 1, 2, 6, 10],0)],
  piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C052.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C052.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [632, 1928, 2032, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case052

namespace Case053

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 3, 5, 10] [([0],3), ([1],5), ([0, 3],10), ([1, 5],10), ([0, 1, 3, 5, 10],3), ([0, 1, 3, 5, 10],0)],
  piece 11 [0, 1, 4, 7, 10] [([1],7), ([1, 7],0), ([0, 1, 7],4), ([0, 1, 4, 7],10), ([0, 1, 4, 7, 10],3), ([0, 1, 4, 7, 10],0)],
  piece 11 [0, 1, 2, 6, 8, 10] [([0],2), ([0, 2],8), ([0, 2, 8],1), ([0, 1, 2, 8],6), ([0, 1, 2, 6, 8],10), ([0, 1, 2, 6, 8, 10],3), ([0, 1, 2, 6, 8, 10],0)],
  piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C053.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C053.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [924, 992, 768, 0, 0, 0, 0, 0, 0, 0, 632] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case053

namespace Case054

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 3, 4, 10] [([0],3), ([1],4), ([0, 3],10), ([1, 4],10), ([0, 1, 3, 4, 10],3), ([0, 1, 3, 4, 10],0)],
  piece 11 [0, 1, 5, 7, 10] [([0],7), ([0, 7],1), ([0, 1, 7],5), ([0, 1, 5, 7],10), ([0, 1, 5, 7, 10],3), ([0, 1, 5, 7, 10],0)],
  piece 11 [0, 1, 2, 6, 8, 10] [([0],2), ([0, 2],8), ([0, 2, 8],1), ([0, 1, 2, 8],6), ([0, 1, 2, 6, 8],10), ([0, 1, 2, 6, 8, 10],3), ([0, 1, 2, 6, 8, 10],0)],
  piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C054.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C054.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [908, 1008, 768, 0, 0, 0, 0, 0, 0, 0, 632] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case054

namespace Case055

private def charts : List CategoricalPiece := [
  piece 11 [0, 1, 3, 5, 10] [([1],5), ([1, 5],0), ([0, 1, 5],3), ([0, 1, 3, 5],10), ([0, 1, 3, 5, 10],3), ([0, 1, 3, 5, 10],0)],
  piece 11 [0, 1, 4, 6, 10] [([1],6), ([1, 6],0), ([0, 1, 6],4), ([0, 1, 4, 6],10), ([0, 1, 4, 6, 10],3), ([0, 1, 4, 6, 10],0)],
  piece 11 [0, 1, 2, 7, 8, 10] [([0],2), ([0, 2],8), ([0, 2, 8],1), ([0, 1, 2, 8],7), ([0, 1, 2, 7, 8],10), ([0, 1, 2, 7, 8, 10],3), ([0, 1, 2, 7, 8, 10],0)],
  piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem excluded (ord : StrictOrder 12 OneMiddleBank.C055.rows)
    (actual : HasAtlasProfile (ofRows ord OneMiddleBank.C055.mark) 7 2 5 2) : False := by
  let target : StrictOrder 11 [892, 992, 768, 0, 0, 0, 0, 0, 0, 0, 664] := orderCheck_sound (by decide +kernel)
  exact reject_small_five_target ord target (by decide +kernel)
    (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel)) actual

#print axioms excluded

end Case055

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
