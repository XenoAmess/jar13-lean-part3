module

public import FiniteTopologyModernSevenSingleMiddleCaseSupport

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame.OneMiddleBank

open Topology

namespace C010

def rows : Rows := [4088, 1800, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let parent : StrictOrder 11 [2040, 1800, 2032, 1536, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  let model : StrictOrder 11 oneMiddleFirstEntry15.rows := orderCheck_sound (by decide +kernel)
  let labels := checkedLabeling parent model ![10, 8, 9, 7, 3, 4, 5, 6, 2, 0, 1] (by decide +kernel) (by decide +kernel)
  have atParent := (oneMiddleFirstCover15 model).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr labels 1))
  have atFull := (cover_iff_certified_beat_deletion ord parent (Fin.last 11) mark
    (by decide +kernel) (by decide +kernel) 1 2).mpr atParent
  exact reject_shallow_source ord atFull

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C010

namespace C011

def rows : Rows := [4088, 2040, 1792, 1792, 0, 0, 0, 0, 0, 0, 0, 1264]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 3, 10] [([0],3), ([0, 3],10), ([0, 3, 10],3), ([0, 3, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 4, 10] [([0],4), ([0, 4],10), ([0, 4, 10],3), ([0, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 5, 10] [([0],5), ([0, 5],10), ([0, 5, 10],3), ([0, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6, 7, 10] [([1],7), ([2],0), ([1, 7],0), ([0, 1, 2, 7],6), ([0, 1, 2, 6, 7],10), ([0, 1, 2, 6, 7, 10],3), ([0, 1, 2, 6, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1020, 896, 896, 0, 0, 0, 0, 0, 0, 0, 632] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C011

namespace C012

def rows : Rows := [2040, 4088, 3840, 1792, 0, 0, 0, 0, 0, 0, 0, 256]
def mark : Fin 12 := 8

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5] [([0],5), ([1],5), ([0, 1, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6] [([0],6), ([1],6), ([0, 1, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7, 10] [([0],7), ([2],10), ([0, 7],1), ([0, 1, 7],10), ([0, 1, 2, 7, 10],1), ([0, 1, 2, 7, 10],3), ([0, 1, 2, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 8] [([0],3), ([1],3), ([2],8), ([0, 1, 3],8), ([0, 1, 2, 3, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1016, 2040, 1792, 768, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C012

namespace C013

def rows : Rows := [4088, 1656, 1920, 1536, 0, 0, 0, 0, 0, 0, 0, 1520]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 3, 10] [([0],3), ([0, 3],10), ([0, 3, 10],3), ([0, 3, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 4, 10] [([0],4), ([0, 4],10), ([0, 4, 10],3), ([0, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 5, 10] [([0],5), ([0, 5],10), ([0, 5, 10],3), ([0, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 6, 10] [([1],6), ([1, 6],10), ([1, 6, 10],3), ([1, 6, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7, 8, 10] [([0],2), ([0, 2],8), ([0, 2, 8],1), ([0, 1, 2, 8],7), ([0, 1, 2, 7, 8],10), ([0, 1, 2, 7, 8, 10],3), ([0, 1, 2, 7, 8, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [828, 960, 768, 0, 0, 0, 0, 0, 0, 0, 760] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C013

namespace C014

def rows : Rows := [4088, 1560, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1520]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 3, 10] [([0],3), ([0, 3],10), ([0, 3, 10],3), ([0, 3, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 4, 10] [([1],4), ([1, 4],10), ([1, 4, 10],3), ([1, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 5, 10] [([1],5), ([1, 5],10), ([1, 5, 10],3), ([1, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 6, 10] [([1],6), ([1, 6],10), ([1, 6, 10],3), ([1, 6, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7, 8, 10] [([0],2), ([0, 2],8), ([0, 2, 8],1), ([0, 1, 2, 8],7), ([0, 1, 2, 7, 8],10), ([0, 1, 2, 7, 8, 10],3), ([0, 1, 2, 7, 8, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [780, 1008, 768, 0, 0, 0, 0, 0, 0, 0, 760] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C014

namespace C015

def rows : Rows := [2040, 3704, 1920, 1536, 0, 0, 0, 0, 0, 0, 0, 1136]
def mark : Fin 12 := 1

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 3, 10] [([0],3), ([0, 3],10), ([0, 3, 10],3), ([0, 3, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 4, 10] [([0],4), ([0, 4],10), ([0, 4, 10],3), ([0, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5, 6, 10] [([1],6), ([1, 6],0), ([0, 1, 6],5), ([0, 1, 5, 6],10), ([0, 1, 5, 6, 10],3), ([0, 1, 5, 6, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 7] [([0],7), ([1],7), ([0, 1, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1020, 960, 768, 0, 0, 0, 0, 0, 0, 0, 568] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C015

namespace C016

def rows : Rows := [2040, 3704, 3968, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5] [([0],5), ([1],5), ([0, 1, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6] [([0],6), ([1],6), ([0, 1, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 7] [([0],7), ([2],7), ([0, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8, 10] [([0],8), ([1],10), ([0, 8],2), ([0, 2, 8],10), ([0, 1, 2, 8, 10],1), ([0, 1, 2, 8, 10],3), ([0, 1, 2, 8, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1016, 1656, 1920, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C016

namespace C017

def rows : Rows := [1784, 3960, 3968, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5] [([0],5), ([1],5), ([0, 1, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6] [([0],6), ([1],6), ([0, 1, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7, 8] [([0],7), ([1],8), ([0, 7],2), ([0, 2, 7],8), ([0, 1, 2, 7, 8],1), ([0, 1, 2, 7, 8],3), ([0, 1, 2, 7, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 2, 10] [([1],10), ([2],10), ([1, 2, 10],1), ([1, 2, 10],3), ([1, 2, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [760, 1912, 1920, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C017

namespace C018

def rows : Rows := [2040, 3608, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 5] [([0],5), ([2],5), ([0, 2, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 6] [([0],6), ([2],6), ([0, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 7] [([0],7), ([2],7), ([0, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8, 10] [([0],8), ([1],10), ([0, 8],2), ([0, 2, 8],10), ([0, 1, 2, 8, 10],1), ([0, 1, 2, 8, 10],3), ([0, 1, 2, 8, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1016, 1560, 2016, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C018

namespace C019

def rows : Rows := [3832, 1816, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 5] [([0],5), ([2],5), ([0, 2, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 6] [([0],6), ([2],6), ([0, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 7] [([0],7), ([2],7), ([0, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8, 10] [([0],10), ([1],8), ([1, 8],2), ([1, 2, 8],10), ([0, 1, 2, 8, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1784, 792, 2016, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C019

def caseGroup01 : List OneMiddleExclusion := [C010.entry, C011.entry, C012.entry, C013.entry, C014.entry, C015.entry, C016.entry, C017.entry, C018.entry, C019.entry]

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame.OneMiddleBank
