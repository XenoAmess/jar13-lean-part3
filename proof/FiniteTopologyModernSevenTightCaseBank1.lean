module

public import FiniteTopologyModernSevenSameCandidateRejection
public import FiniteTopologyModernSevenHeightOneProfiles
import all FiniteTopologyModernTwelveSevenDeepRows

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame.TightSplitBank

namespace C04

def rows : Rows := [4088, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 264, 760]

def mark : Fin 12 := 0

private def survivorRows : Rows := [508, 124, 0, 0, 0, 0, 0, 0, 0, 132, 380]

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],2), ([9],2), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],2), ([0, 1, 2, 9, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 3, 10] [([0],3), ([1],3), ([0, 1, 3],10), ([0, 1, 3, 10],2), ([0, 1, 3, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4, 10] [([0],4), ([1],4), ([0, 1, 4],10), ([0, 1, 4, 10],2), ([0, 1, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5, 10] [([0],5), ([1],5), ([0, 1, 5],10), ([0, 1, 5, 10],2), ([0, 1, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6, 10] [([0],6), ([1],6), ([0, 1, 6],10), ([0, 1, 6, 10],2), ([0, 1, 6, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 7, 8, 9, 10] [([9],7), ([7, 9],0), ([0, 7, 9],8), ([0, 7, 8, 9],10), ([0, 7, 8, 9, 10],2), ([0, 7, 8, 9, 10],0)]
]

theorem result (ord : StrictOrder 12 rows)
    (actual : HasAtlasProfile (ofRows ord mark) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord mark) slot := by
  let after : StrictOrder 11 survivorRows := orderCheck_sound (by decide +kernel)
  exact False.elim (reject_low_survivor ord after (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound after (pieces := charts) (by decide +kernel)) actual)

#print axioms result

end C04

namespace C05

def rows : Rows := [4088, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1008]

def mark : Fin 12 := 0

private def survivorRows : Rows := [508, 124, 0, 0, 0, 0, 0, 0, 0, 132, 504]

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8, 9, 10] [([1],2), ([9],2), ([1, 2, 9],0), ([0, 1, 2, 9],8), ([0, 1, 2, 8, 9],10), ([0, 1, 2, 8, 9, 10],3), ([0, 1, 2, 8, 9, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 3, 10] [([0],3), ([1],3), ([0, 1, 3],10), ([0, 1, 3, 10],3), ([0, 1, 3, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4, 10] [([0],4), ([1],4), ([0, 1, 4],10), ([0, 1, 4, 10],3), ([0, 1, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5, 10] [([0],5), ([1],5), ([0, 1, 5],10), ([0, 1, 5, 10],3), ([0, 1, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6, 10] [([0],6), ([1],6), ([0, 1, 6],10), ([0, 1, 6, 10],3), ([0, 1, 6, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 7, 9, 10] [([0],7), ([9],7), ([0, 7, 9],10), ([0, 7, 9, 10],3), ([0, 7, 9, 10],0)]
]

theorem result (ord : StrictOrder 12 rows)
    (actual : HasAtlasProfile (ofRows ord mark) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord mark) slot := by
  let after : StrictOrder 11 survivorRows := orderCheck_sound (by decide +kernel)
  exact False.elim (reject_low_survivor ord after (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound after (pieces := charts) (by decide +kernel)) actual)

#print axioms result

end C05

namespace C06

def rows : Rows := [4088, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 280, 744]

def mark : Fin 12 := 0

private def survivorRows : Rows := [508, 124, 0, 0, 0, 0, 0, 0, 0, 140, 372]

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],2), ([9],2), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],2), ([0, 1, 2, 9, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 3, 9] [([0],3), ([1],3), ([0, 1, 3],9), ([0, 1, 3, 9],2), ([0, 1, 3, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4, 10] [([0],4), ([1],4), ([0, 1, 4],10), ([0, 1, 4, 10],2), ([0, 1, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5, 10] [([0],5), ([1],5), ([0, 1, 5],10), ([0, 1, 5, 10],2), ([0, 1, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6, 10] [([0],6), ([1],6), ([0, 1, 6],10), ([0, 1, 6, 10],2), ([0, 1, 6, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 7, 8, 9, 10] [([9],7), ([7, 9],0), ([0, 7, 9],8), ([0, 7, 8, 9],10), ([0, 7, 8, 9, 10],2), ([0, 7, 8, 9, 10],0)]
]

theorem result (ord : StrictOrder 12 rows)
    (actual : HasAtlasProfile (ofRows ord mark) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord mark) slot := by
  let after : StrictOrder 11 survivorRows := orderCheck_sound (by decide +kernel)
  exact False.elim (reject_low_survivor ord after (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound after (pieces := charts) (by decide +kernel)) actual)

#print axioms result

end C06

namespace C07

def rows : Rows := [4088, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 280, 992]

def mark : Fin 12 := 0

private def survivorRows : Rows := [508, 124, 0, 0, 0, 0, 0, 0, 0, 140, 496]

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9] [([0],2), ([1],2), ([0, 1, 2],9), ([0, 1, 2, 9],2), ([0, 1, 2, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 3, 8, 9, 10] [([1],3), ([9],3), ([1, 3, 9],0), ([0, 1, 3, 9],8), ([0, 1, 3, 8, 9],10), ([0, 1, 3, 8, 9, 10],4), ([0, 1, 3, 8, 9, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4, 10] [([0],4), ([1],4), ([0, 1, 4],10), ([0, 1, 4, 10],4), ([0, 1, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5, 10] [([0],5), ([1],5), ([0, 1, 5],10), ([0, 1, 5, 10],4), ([0, 1, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6, 10] [([0],6), ([1],6), ([0, 1, 6],10), ([0, 1, 6, 10],4), ([0, 1, 6, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 7, 9, 10] [([0],7), ([9],7), ([0, 7, 9],10), ([0, 7, 9, 10],4), ([0, 7, 9, 10],0)]
]

theorem result (ord : StrictOrder 12 rows)
    (actual : HasAtlasProfile (ofRows ord mark) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord mark) slot := by
  let after : StrictOrder 11 survivorRows := orderCheck_sound (by decide +kernel)
  exact False.elim (reject_low_survivor ord after (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound after (pieces := charts) (by decide +kernel)) actual)

#print axioms result

end C07

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame.TightSplitBank
