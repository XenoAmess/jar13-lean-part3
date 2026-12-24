module

public import FiniteTopologyModernSevenSameCandidateRejection
public import FiniteTopologyModernSevenHeightOneProfiles
import all FiniteTopologyModernTwelveSevenDeepRows

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame.TightSplitBank

namespace C08

def rows : Rows := [4088, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 312, 712]

def mark : Fin 12 := 0

private def survivorRows : Rows := [508, 124, 0, 0, 0, 0, 0, 0, 0, 156, 356]

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],2), ([9],2), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],2), ([0, 1, 2, 9, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 3, 9] [([0],3), ([1],3), ([0, 1, 3],9), ([0, 1, 3, 9],2), ([0, 1, 3, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4, 9] [([0],4), ([1],4), ([0, 1, 4],9), ([0, 1, 4, 9],2), ([0, 1, 4, 9],0)],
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

end C08

namespace C09

def rows : Rows := [4088, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 312, 960]

def mark : Fin 12 := 0

private def survivorRows : Rows := [508, 124, 0, 0, 0, 0, 0, 0, 0, 156, 480]

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9] [([0],2), ([1],2), ([0, 1, 2],9), ([0, 1, 2, 9],2), ([0, 1, 2, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 3, 9] [([0],3), ([1],3), ([0, 1, 3],9), ([0, 1, 3, 9],2), ([0, 1, 3, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4, 8, 9, 10] [([1],4), ([9],4), ([1, 4, 9],0), ([0, 1, 4, 9],8), ([0, 1, 4, 8, 9],10), ([0, 1, 4, 8, 9, 10],5), ([0, 1, 4, 8, 9, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5, 10] [([0],5), ([1],5), ([0, 1, 5],10), ([0, 1, 5, 10],5), ([0, 1, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6, 10] [([0],6), ([1],6), ([0, 1, 6],10), ([0, 1, 6, 10],5), ([0, 1, 6, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 7, 9, 10] [([0],7), ([9],7), ([0, 7, 9],10), ([0, 7, 9, 10],5), ([0, 7, 9, 10],0)]
]

theorem result (ord : StrictOrder 12 rows)
    (actual : HasAtlasProfile (ofRows ord mark) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord mark) slot := by
  let after : StrictOrder 11 survivorRows := orderCheck_sound (by decide +kernel)
  exact False.elim (reject_low_survivor ord after (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound after (pieces := charts) (by decide +kernel)) actual)

#print axioms result

end C09

namespace C10

def rows : Rows := [4088, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 376, 896]

def mark : Fin 12 := 0

private def survivorRows : Rows := [508, 124, 0, 0, 0, 0, 0, 0, 0, 188, 448]

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9] [([0],2), ([1],2), ([0, 1, 2],9), ([0, 1, 2, 9],2), ([0, 1, 2, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 3, 9] [([0],3), ([1],3), ([0, 1, 3],9), ([0, 1, 3, 9],2), ([0, 1, 3, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4, 9] [([0],4), ([1],4), ([0, 1, 4],9), ([0, 1, 4, 9],2), ([0, 1, 4, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5, 8, 9, 10] [([1],5), ([9],5), ([1, 5, 9],0), ([0, 1, 5, 9],8), ([0, 1, 5, 8, 9],10), ([0, 1, 5, 8, 9, 10],6), ([0, 1, 5, 8, 9, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6, 10] [([0],6), ([1],6), ([0, 1, 6],10), ([0, 1, 6, 10],6), ([0, 1, 6, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 7, 9, 10] [([0],7), ([9],7), ([0, 7, 9],10), ([0, 7, 9, 10],6), ([0, 7, 9, 10],0)]
]

theorem result (ord : StrictOrder 12 rows)
    (actual : HasAtlasProfile (ofRows ord mark) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord mark) slot := by
  let after : StrictOrder 11 survivorRows := orderCheck_sound (by decide +kernel)
  exact False.elim (reject_low_survivor ord after (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound after (pieces := charts) (by decide +kernel)) actual)

#print axioms result

end C10

namespace C11

def rows : Rows := [4088, 1016, 248, 0, 0, 0, 0, 0, 0, 0, 504, 768]

def mark : Fin 12 := 0

private def survivorRows : Rows := [508, 124, 0, 0, 0, 0, 0, 0, 0, 252, 384]

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9] [([0],2), ([1],2), ([0, 1, 2],9), ([0, 1, 2, 9],2), ([0, 1, 2, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 3, 9] [([0],3), ([1],3), ([0, 1, 3],9), ([0, 1, 3, 9],2), ([0, 1, 3, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4, 9] [([0],4), ([1],4), ([0, 1, 4],9), ([0, 1, 4, 9],2), ([0, 1, 4, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5, 9] [([0],5), ([1],5), ([0, 1, 5],9), ([0, 1, 5, 9],2), ([0, 1, 5, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6, 8, 9, 10] [([1],6), ([9],6), ([1, 6, 9],0), ([0, 1, 6, 9],8), ([0, 1, 6, 8, 9],10), ([0, 1, 6, 8, 9, 10],7), ([0, 1, 6, 8, 9, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 7, 9, 10] [([0],7), ([9],7), ([0, 7, 9],10), ([0, 7, 9, 10],7), ([0, 7, 9, 10],0)]
]

theorem result (ord : StrictOrder 12 rows)
    (actual : HasAtlasProfile (ofRows ord mark) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord mark) slot := by
  let after : StrictOrder 11 survivorRows := orderCheck_sound (by decide +kernel)
  exact False.elim (reject_low_survivor ord after (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound after (pieces := charts) (by decide +kernel)) actual)

#print axioms result

end C11

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame.TightSplitBank
