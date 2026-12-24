module

public import FiniteTopologyModernSevenSingleMiddleCaseSupport

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame.OneMiddleBank

open Topology

namespace C070

def rows : Rows := [4088, 1848, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1264]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 3, 10] [([0],3), ([0, 3],10), ([0, 3, 10],3), ([0, 3, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 4, 10] [([0],4), ([0, 4],10), ([0, 4, 10],3), ([0, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 5, 10] [([1],5), ([1, 5],10), ([1, 5, 10],3), ([1, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6, 7, 10] [([0],2), ([0, 2],7), ([0, 2, 7],1), ([0, 1, 2, 7],6), ([0, 1, 2, 6, 7],10), ([0, 1, 2, 6, 7, 10],3), ([0, 1, 2, 6, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [924, 992, 896, 0, 0, 0, 0, 0, 0, 0, 632] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C070

namespace C071

def rows : Rows := [4088, 1816, 2016, 1792, 0, 0, 0, 0, 0, 0, 0, 1264]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 3, 10] [([0],3), ([0, 3],10), ([0, 3, 10],3), ([0, 3, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 4, 10] [([1],4), ([1, 4],10), ([1, 4, 10],3), ([1, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 5, 10] [([1],5), ([1, 5],10), ([1, 5, 10],3), ([1, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6, 7, 10] [([0],2), ([0, 2],7), ([0, 2, 7],1), ([0, 1, 2, 7],6), ([0, 1, 2, 6, 7],10), ([0, 1, 2, 6, 7, 10],3), ([0, 1, 2, 6, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [908, 1008, 896, 0, 0, 0, 0, 0, 0, 0, 632] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C071

namespace C072

def rows : Rows := [2040, 3896, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1072]
def mark : Fin 12 := 1

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 3, 10] [([0],3), ([0, 3],10), ([0, 3, 10],3), ([0, 3, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4, 5, 10] [([1],5), ([1, 5],0), ([0, 1, 5],4), ([0, 1, 4, 5],10), ([0, 1, 4, 5, 10],3), ([0, 1, 4, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6] [([0],6), ([1],6), ([0, 1, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7] [([0],2), ([1],7), ([0, 2],7), ([0, 1, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1020, 992, 896, 0, 0, 0, 0, 0, 0, 0, 536] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C072

namespace C073

def rows : Rows := [2040, 3896, 4032, 1792, 0, 0, 0, 0, 0, 0, 0, 256]
def mark : Fin 12 := 8

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5] [([0],5), ([1],5), ([0, 1, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 6] [([0],6), ([2],6), ([0, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7, 10] [([0],7), ([1],10), ([0, 7],2), ([0, 2, 7],10), ([0, 1, 2, 7, 10],1), ([0, 1, 2, 7, 10],3), ([0, 1, 2, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1016, 1848, 1984, 768, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C073

namespace C074

def rows : Rows := [1912, 4024, 4032, 1792, 0, 0, 0, 0, 0, 0, 0, 256]
def mark : Fin 12 := 8

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5] [([0],5), ([1],5), ([0, 1, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6, 7] [([0],6), ([1],7), ([0, 6],2), ([0, 2, 6],7), ([0, 1, 2, 6, 7],1), ([0, 1, 2, 6, 7],3), ([0, 1, 2, 6, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 2, 10] [([1],10), ([2],10), ([1, 2, 10],1), ([1, 2, 10],3), ([1, 2, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [888, 1976, 1984, 768, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C074

namespace C075

def rows : Rows := [2040, 3864, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 256]
def mark : Fin 12 := 8

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 5] [([0],5), ([2],5), ([0, 2, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 6] [([0],6), ([2],6), ([0, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7, 10] [([0],7), ([1],10), ([0, 7],2), ([0, 2, 7],10), ([0, 1, 2, 7, 10],1), ([0, 1, 2, 7, 10],3), ([0, 1, 2, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1016, 1816, 2016, 768, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C075

namespace C076

def rows : Rows := [3960, 1944, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 256]
def mark : Fin 12 := 8

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 5] [([0],5), ([2],5), ([0, 2, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 6] [([0],6), ([2],6), ([0, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7, 10] [([0],10), ([1],7), ([1, 7],2), ([1, 2, 7],10), ([0, 1, 2, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1912, 920, 2016, 768, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C076

namespace C077

def rows : Rows := [1912, 3976, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 256]
def mark : Fin 12 := 8

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 4] [([0],4), ([2],4), ([0, 2, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 5] [([0],5), ([2],5), ([0, 2, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6, 7] [([0],6), ([1],7), ([0, 6],2), ([0, 2, 6],7), ([0, 1, 2, 6, 7],1), ([0, 1, 2, 6, 7],3), ([0, 1, 2, 6, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 2, 10] [([1],10), ([2],10), ([1, 2, 10],1), ([1, 2, 10],3), ([1, 2, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [888, 1928, 2032, 768, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C077

namespace C078

def rows : Rows := [1848, 4040, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 256]
def mark : Fin 12 := 8

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 4] [([0],4), ([2],4), ([0, 2, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 5, 6] [([0],5), ([1],6), ([0, 5],2), ([0, 2, 5],6), ([0, 1, 2, 5, 6],1), ([0, 1, 2, 5, 6],3), ([0, 1, 2, 5, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 2, 7] [([1],7), ([2],7), ([1, 2, 7],1), ([1, 2, 7],3), ([1, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 2, 10] [([1],10), ([2],10), ([1, 2, 10],1), ([1, 2, 10],3), ([1, 2, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [824, 1992, 2032, 768, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C078

namespace C079

def rows : Rows := [4088, 1848, 4032, 1792, 0, 0, 0, 0, 0, 0, 0, 256]
def mark : Fin 12 := 8

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 5, 6] [([1],5), ([2],6), ([1, 5],0), ([0, 1, 5],6), ([0, 1, 2, 5, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 7] [([0],7), ([2],7), ([0, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 10] [([0],10), ([2],10), ([0, 2, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [2040, 824, 1984, 768, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C079

def caseGroup07 : List OneMiddleExclusion := [C070.entry, C071.entry, C072.entry, C073.entry, C074.entry, C075.entry, C076.entry, C077.entry, C078.entry, C079.entry]

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame.OneMiddleBank
