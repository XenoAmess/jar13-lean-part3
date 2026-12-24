module

public import FiniteTopologyModernSevenSingleMiddleCaseSupport

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame.OneMiddleBank

open Topology

namespace C050

def rows : Rows := [2040, 3640, 4032, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5] [([0],5), ([1],5), ([0, 1, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 6] [([0],6), ([2],6), ([0, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 7] [([0],7), ([2],7), ([0, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8, 10] [([0],8), ([1],10), ([0, 8],2), ([0, 2, 8],10), ([0, 1, 2, 8, 10],1), ([0, 1, 2, 8, 10],3), ([0, 1, 2, 8, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1016, 1592, 1984, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C050

namespace C051

def rows : Rows := [3832, 1848, 4032, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5] [([0],5), ([1],5), ([0, 1, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 6] [([0],6), ([2],6), ([0, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 7] [([0],7), ([2],7), ([0, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8, 10] [([0],10), ([1],8), ([1, 8],2), ([1, 2, 8],10), ([0, 1, 2, 8, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1784, 824, 1984, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C051

namespace C052

def rows : Rows := [1656, 3976, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 4] [([0],4), ([2],4), ([0, 2, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 5] [([0],5), ([2],5), ([0, 2, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6, 7] [([0],6), ([1],7), ([0, 6],2), ([0, 2, 6],7), ([0, 1, 2, 6, 7],1), ([0, 1, 2, 6, 7],3), ([0, 1, 2, 6, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 2, 8] [([1],8), ([2],8), ([1, 2, 8],1), ([1, 2, 8],3), ([1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 2, 10] [([1],10), ([2],10), ([1, 2, 10],1), ([1, 2, 10],3), ([1, 2, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [632, 1928, 2032, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C052

namespace C053

def rows : Rows := [3832, 1848, 1984, 1536, 0, 0, 0, 0, 0, 0, 0, 1264]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 3, 10] [([0],3), ([0, 3],10), ([0, 3, 10],3), ([0, 3, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 4, 10] [([0],4), ([0, 4],10), ([0, 4, 10],3), ([0, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 5, 10] [([1],5), ([1, 5],10), ([1, 5, 10],3), ([1, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6, 7, 10] [([0],7), ([0, 7],1), ([0, 1, 7],6), ([0, 1, 6, 7],10), ([0, 1, 6, 7, 10],3), ([0, 1, 6, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [924, 992, 768, 0, 0, 0, 0, 0, 0, 0, 632] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C053

namespace C054

def rows : Rows := [3832, 1816, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1264]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 3, 10] [([0],3), ([0, 3],10), ([0, 3, 10],3), ([0, 3, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 4, 10] [([1],4), ([1, 4],10), ([1, 4, 10],3), ([1, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 5, 10] [([1],5), ([1, 5],10), ([1, 5, 10],3), ([1, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6, 7, 10] [([0],7), ([0, 7],1), ([0, 1, 7],6), ([0, 1, 6, 7],10), ([0, 1, 6, 7, 10],3), ([0, 1, 6, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [908, 1008, 768, 0, 0, 0, 0, 0, 0, 0, 632] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C054

namespace C055

def rows : Rows := [1784, 3896, 1984, 1536, 0, 0, 0, 0, 0, 0, 0, 1328]
def mark : Fin 12 := 1

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 3, 10] [([0],3), ([0, 3],10), ([0, 3, 10],3), ([0, 3, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 4, 10] [([0],4), ([0, 4],10), ([0, 4, 10],3), ([0, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5] [([0],5), ([1],5), ([0, 1, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6] [([0],6), ([1],6), ([0, 1, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7, 8, 10] [([0],2), ([0, 2],8), ([0, 2, 8],1), ([0, 1, 2, 8],7), ([0, 1, 2, 7, 8],10), ([0, 1, 2, 7, 8, 10],3), ([0, 1, 2, 7, 8, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [892, 992, 768, 0, 0, 0, 0, 0, 0, 0, 664] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C055

namespace C056

def rows : Rows := [3704, 1928, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 1136]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [1, 3, 10] [([1],3), ([1, 3],10), ([1, 3, 10],9), ([1, 3, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 4, 10] [([1],4), ([1, 4],10), ([1, 4, 10],9), ([1, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5, 6, 10] [([0],6), ([0, 6],1), ([0, 1, 6],5), ([0, 1, 5, 6],10), ([0, 1, 5, 6, 10],9), ([0, 1, 5, 6, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 7] [([0],7), ([1],7), ([0, 1, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],9), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [964, 1016, 768, 0, 0, 0, 0, 0, 0, 0, 568] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C056

namespace C057

def rows : Rows := [1784, 3896, 4032, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5] [([0],5), ([1],5), ([0, 1, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 6] [([0],6), ([2],6), ([0, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7, 8] [([0],7), ([1],8), ([0, 7],2), ([0, 2, 7],8), ([0, 1, 2, 7, 8],1), ([0, 1, 2, 7, 8],3), ([0, 1, 2, 7, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 2, 10] [([1],10), ([2],10), ([1, 2, 10],1), ([1, 2, 10],3), ([1, 2, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [760, 1848, 1984, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C057

namespace C058

def rows : Rows := [1784, 3864, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 5] [([0],5), ([2],5), ([0, 2, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 6] [([0],6), ([2],6), ([0, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7, 8] [([0],7), ([1],8), ([0, 7],2), ([0, 2, 7],8), ([0, 1, 2, 7, 8],1), ([0, 1, 2, 7, 8],3), ([0, 1, 2, 7, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 2, 10] [([1],10), ([2],10), ([1, 2, 10],1), ([1, 2, 10],3), ([1, 2, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [760, 1816, 2016, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C058

namespace C059

def rows : Rows := [1656, 3992, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 5] [([0],5), ([2],5), ([0, 2, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6, 7] [([0],6), ([1],7), ([0, 6],2), ([0, 2, 6],7), ([0, 1, 2, 6, 7],1), ([0, 1, 2, 6, 7],3), ([0, 1, 2, 6, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 2, 8] [([1],8), ([2],8), ([1, 2, 8],1), ([1, 2, 8],3), ([1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 2, 10] [([1],10), ([2],10), ([1, 2, 10],1), ([1, 2, 10],3), ([1, 2, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [632, 1944, 2016, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C059

def caseGroup05 : List OneMiddleExclusion := [C050.entry, C051.entry, C052.entry, C053.entry, C054.entry, C055.entry, C056.entry, C057.entry, C058.entry, C059.entry]

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame.OneMiddleBank
