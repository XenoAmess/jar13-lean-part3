module

public import FiniteTopologyModernSevenSameCandidateRejection
public import FiniteTopologyModernSevenHeightOneProfiles
import all FiniteTopologyModernTwelveSevenDeepRows

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame.TightSplitBank

namespace C20

def rows : Rows := [4088, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 504, 520]

def mark : Fin 12 := 0

private def survivorRows : Rows := [508, 252, 0, 0, 0, 0, 0, 0, 0, 252, 260]

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],2), ([9],2), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],2), ([0, 1, 2, 9, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 3, 9] [([0],3), ([1],3), ([0, 1, 3],9), ([0, 1, 3, 9],2), ([0, 1, 3, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4, 9] [([0],4), ([1],4), ([0, 1, 4],9), ([0, 1, 4, 9],2), ([0, 1, 4, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5, 9] [([0],5), ([1],5), ([0, 1, 5],9), ([0, 1, 5, 9],2), ([0, 1, 5, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6, 9] [([0],6), ([1],6), ([0, 1, 6],9), ([0, 1, 6, 9],2), ([0, 1, 6, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 7, 8, 9, 10] [([1],7), ([9],7), ([1, 7, 9],0), ([0, 1, 7, 9],8), ([0, 1, 7, 8, 9],10), ([0, 1, 7, 8, 9, 10],2), ([0, 1, 7, 8, 9, 10],0)]
]

theorem result (ord : StrictOrder 12 rows)
    (actual : HasAtlasProfile (ofRows ord mark) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord mark) slot := by
  let after : StrictOrder 11 survivorRows := orderCheck_sound (by decide +kernel)
  exact False.elim (reject_low_survivor ord after (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound after (pieces := charts) (by decide +kernel)) actual)

#print axioms result

end C20

namespace C21

def rows : Rows := [4088, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 520, 1008]

def mark : Fin 12 := 0

private def survivorRows : Rows := [508, 252, 0, 0, 0, 0, 0, 0, 0, 260, 504]

theorem result (ord : StrictOrder 12 rows)
    (actual : HasAtlasProfile (ofRows ord mark) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord mark) slot := by
  let after : StrictOrder 11 survivorRows := orderCheck_sound (by decide +kernel)
  let dense : StrictOrder 11 [508, 252, 0, 0, 0, 0, 0, 0, 0, 260, 504] := orderCheck_sound (by decide +kernel)
  exact False.elim (reject_deep_survivor ord after (mark := mark) (by decide +kernel)
    (DeepEightComparability.no_firstCover_of_encodedDenseRetract after dense
      ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (by decide +kernel) (by decide +kernel)) actual)

#print axioms result

end C21

namespace C22

def rows : Rows := [4088, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 536, 992]

def mark : Fin 12 := 0

private def survivorRows : Rows := [508, 252, 0, 0, 0, 0, 0, 0, 0, 268, 496]

theorem result (ord : StrictOrder 12 rows)
    (actual : HasAtlasProfile (ofRows ord mark) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord mark) slot := by
  let after : StrictOrder 11 survivorRows := orderCheck_sound (by decide +kernel)
  let dense : StrictOrder 11 [508, 252, 0, 0, 0, 0, 0, 0, 0, 268, 496] := orderCheck_sound (by decide +kernel)
  exact False.elim (reject_deep_survivor ord after (mark := mark) (by decide +kernel)
    (DeepEightComparability.no_firstCover_of_encodedDenseRetract after dense
      ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (by decide +kernel) (by decide +kernel)) actual)

#print axioms result

end C22

namespace C23

def rows : Rows := [4088, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 568, 960]

def mark : Fin 12 := 0

private def survivorRows : Rows := [508, 252, 0, 0, 0, 0, 0, 0, 0, 284, 480]

theorem result (ord : StrictOrder 12 rows)
    (actual : HasAtlasProfile (ofRows ord mark) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord mark) slot := by
  let after : StrictOrder 11 survivorRows := orderCheck_sound (by decide +kernel)
  let dense : StrictOrder 11 [508, 252, 0, 0, 0, 0, 0, 0, 0, 284, 480] := orderCheck_sound (by decide +kernel)
  exact False.elim (reject_deep_survivor ord after (mark := mark) (by decide +kernel)
    (DeepEightComparability.no_firstCover_of_encodedDenseRetract after dense
      ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (by decide +kernel) (by decide +kernel)) actual)

#print axioms result

end C23

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame.TightSplitBank
