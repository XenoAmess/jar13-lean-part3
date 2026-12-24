module

public import FiniteTopologyModernSevenSingleMiddleCaseSupport

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame.OneMiddleBank

open Topology

namespace C020

def rows : Rows := [1784, 3848, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 4] [([0],4), ([2],4), ([0, 2, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 5] [([0],5), ([2],5), ([0, 2, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 6] [([0],6), ([2],6), ([0, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7, 8] [([0],7), ([1],8), ([0, 7],2), ([0, 2, 7],8), ([0, 1, 2, 7, 8],1), ([0, 1, 2, 7, 8],3), ([0, 1, 2, 7, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 2, 10] [([1],10), ([2],10), ([1, 2, 10],1), ([1, 2, 10],3), ([1, 2, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [760, 1800, 2032, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C020

namespace C021

def rows : Rows := [3704, 1928, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 4] [([0],4), ([2],4), ([0, 2, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 5] [([0],5), ([2],5), ([0, 2, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 6] [([0],6), ([2],6), ([0, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 2, 7] [([1],7), ([2],7), ([1, 2, 7],1), ([1, 2, 7],3), ([1, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8, 10] [([0],10), ([1],8), ([1, 8],2), ([1, 2, 8],10), ([0, 1, 2, 8, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1656, 904, 2032, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C021

namespace C022

def rows : Rows := [4088, 1656, 3968, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5] [([0],5), ([1],5), ([0, 1, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6, 7] [([1],6), ([2],7), ([1, 6],0), ([0, 1, 6],7), ([0, 1, 2, 6, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 8] [([0],8), ([2],8), ([0, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 10] [([0],10), ([2],10), ([0, 2, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [2040, 632, 1920, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C022

namespace C023

def rows : Rows := [4088, 1592, 4032, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 5, 6] [([1],5), ([2],6), ([1, 5],0), ([0, 1, 5],6), ([0, 1, 2, 5, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 7] [([0],7), ([2],7), ([0, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 8] [([0],8), ([2],8), ([0, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 10] [([0],10), ([2],10), ([0, 2, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [2040, 568, 1984, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C023

namespace C024

def rows : Rows := [3832, 1912, 1920, 1536, 0, 0, 0, 0, 0, 0, 0, 1264]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 3, 10] [([0],3), ([0, 3],10), ([0, 3, 10],3), ([0, 3, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 4, 10] [([0],4), ([0, 4],10), ([0, 4, 10],3), ([0, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 5, 10] [([0],5), ([0, 5],10), ([0, 5, 10],3), ([0, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6, 7, 10] [([0],7), ([0, 7],1), ([0, 1, 7],6), ([0, 1, 6, 7],10), ([0, 1, 6, 7, 10],3), ([0, 1, 6, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [956, 960, 768, 0, 0, 0, 0, 0, 0, 0, 632] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C024

namespace C025

def rows : Rows := [3832, 1800, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 1264]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [1, 3, 10] [([1],3), ([1, 3],10), ([1, 3, 10],9), ([1, 3, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 4, 10] [([1],4), ([1, 4],10), ([1, 4, 10],9), ([1, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 5, 10] [([1],5), ([1, 5],10), ([1, 5, 10],9), ([1, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6, 7, 10] [([0],7), ([0, 7],1), ([0, 1, 7],6), ([0, 1, 6, 7],10), ([0, 1, 6, 7, 10],9), ([0, 1, 6, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],9), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [900, 1016, 768, 0, 0, 0, 0, 0, 0, 0, 632] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C025

namespace C026

def rows : Rows := [4088, 1912, 1920, 1536, 0, 0, 0, 0, 0, 0, 0, 1520]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 3, 10] [([0],3), ([0, 3],10), ([0, 3, 10],3), ([0, 3, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 4, 10] [([0],4), ([0, 4],10), ([0, 4, 10],3), ([0, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 5, 10] [([0],5), ([0, 5],10), ([0, 5, 10],3), ([0, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6, 8, 10] [([0],2), ([0, 2],8), ([0, 2, 8],1), ([0, 1, 2, 8],6), ([0, 1, 2, 6, 8],10), ([0, 1, 2, 6, 8, 10],3), ([0, 1, 2, 6, 8, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 7, 10] [([0],7), ([1],7), ([0, 1, 7],10), ([0, 1, 7, 10],3), ([0, 1, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [956, 960, 768, 0, 0, 0, 0, 0, 0, 0, 760] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C026

namespace C027

def rows : Rows := [4088, 1800, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 1520]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [1, 3, 10] [([1],3), ([1, 3],10), ([1, 3, 10],7), ([1, 3, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 4, 10] [([1],4), ([1, 4],10), ([1, 4, 10],7), ([1, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 5, 10] [([1],5), ([1, 5],10), ([1, 5, 10],7), ([1, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6, 8, 10] [([0],2), ([0, 2],8), ([0, 2, 8],1), ([0, 1, 2, 8],6), ([0, 1, 2, 6, 8],10), ([0, 1, 2, 6, 8, 10],7), ([0, 1, 2, 6, 8, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 7, 10] [([0],7), ([1],7), ([0, 1, 7],10), ([0, 1, 7, 10],7), ([0, 1, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],7), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [900, 1016, 768, 0, 0, 0, 0, 0, 0, 0, 760] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C027

namespace C028

def rows : Rows := [2040, 3960, 1920, 1536, 0, 0, 0, 0, 0, 0, 0, 1392]
def mark : Fin 12 := 1

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 3, 10] [([0],3), ([0, 3],10), ([0, 3, 10],3), ([0, 3, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 4, 10] [([0],4), ([0, 4],10), ([0, 4, 10],3), ([0, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5, 6, 10] [([1],6), ([1, 6],0), ([0, 1, 6],5), ([0, 1, 5, 6],10), ([0, 1, 5, 6, 10],3), ([0, 1, 5, 6, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 7, 10] [([0],7), ([1],7), ([0, 1, 7],10), ([0, 1, 7, 10],3), ([0, 1, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1020, 960, 768, 0, 0, 0, 0, 0, 0, 0, 696] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C028

namespace C029

def rows : Rows := [2040, 3960, 3968, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5] [([0],5), ([1],5), ([0, 1, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6] [([0],6), ([1],6), ([0, 1, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7, 10] [([0],7), ([1],10), ([0, 7],2), ([0, 2, 7],10), ([0, 1, 2, 7, 10],1), ([0, 1, 2, 7, 10],3), ([0, 1, 2, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],8), ([1],8), ([2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1016, 1912, 1920, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C029

def caseGroup02 : List OneMiddleExclusion := [C020.entry, C021.entry, C022.entry, C023.entry, C024.entry, C025.entry, C026.entry, C027.entry, C028.entry, C029.entry]

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame.OneMiddleBank
