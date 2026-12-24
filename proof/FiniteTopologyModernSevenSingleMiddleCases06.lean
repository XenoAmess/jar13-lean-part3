module

public import FiniteTopologyModernSevenSingleMiddleCaseSupport

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame.OneMiddleBank

open Topology

namespace C060

def rows : Rows := [4088, 1848, 1984, 1536, 0, 0, 0, 0, 0, 0, 0, 1520]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 3, 10] [([0],3), ([0, 3],10), ([0, 3, 10],3), ([0, 3, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 4, 10] [([0],4), ([0, 4],10), ([0, 4, 10],3), ([0, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 5, 10] [([1],5), ([1, 5],10), ([1, 5, 10],3), ([1, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6, 8, 10] [([0],2), ([0, 2],8), ([0, 2, 8],1), ([0, 1, 2, 8],6), ([0, 1, 2, 6, 8],10), ([0, 1, 2, 6, 8, 10],3), ([0, 1, 2, 6, 8, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 7, 10] [([0],7), ([1],7), ([0, 1, 7],10), ([0, 1, 7, 10],3), ([0, 1, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [924, 992, 768, 0, 0, 0, 0, 0, 0, 0, 760] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C060

namespace C061

def rows : Rows := [4088, 1816, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1520]
def mark : Fin 12 := 0

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 3, 10] [([0],3), ([0, 3],10), ([0, 3, 10],3), ([0, 3, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 4, 10] [([1],4), ([1, 4],10), ([1, 4, 10],3), ([1, 4, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 5, 10] [([1],5), ([1, 5],10), ([1, 5, 10],3), ([1, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6, 8, 10] [([0],2), ([0, 2],8), ([0, 2, 8],1), ([0, 1, 2, 8],6), ([0, 1, 2, 6, 8],10), ([0, 1, 2, 6, 8, 10],3), ([0, 1, 2, 6, 8, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 7, 10] [([0],7), ([1],7), ([0, 1, 7],10), ([0, 1, 7, 10],3), ([0, 1, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [908, 1008, 768, 0, 0, 0, 0, 0, 0, 0, 760] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C061

namespace C062

def rows : Rows := [2040, 3896, 1984, 1536, 0, 0, 0, 0, 0, 0, 0, 1328]
def mark : Fin 12 := 1

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 3, 10] [([0],3), ([0, 3],10), ([0, 3, 10],3), ([0, 3, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4, 5, 10] [([1],5), ([1, 5],0), ([0, 1, 5],4), ([0, 1, 4, 5],10), ([0, 1, 4, 5, 10],3), ([0, 1, 4, 5, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 6] [([0],6), ([1],6), ([0, 1, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 7, 10] [([0],7), ([1],7), ([0, 1, 7],10), ([0, 1, 7, 10],3), ([0, 1, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],2), ([1],8), ([0, 2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 9, 10] [([0],2), ([1],9), ([0, 2],9), ([0, 1, 2, 9],10), ([0, 1, 2, 9, 10],3), ([0, 1, 2, 9, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1020, 992, 768, 0, 0, 0, 0, 0, 0, 0, 664] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C062

namespace C063

def rows : Rows := [2040, 3896, 4032, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5] [([0],5), ([1],5), ([0, 1, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 6] [([0],6), ([2],6), ([0, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7, 10] [([0],7), ([1],10), ([0, 7],2), ([0, 2, 7],10), ([0, 1, 2, 7, 10],1), ([0, 1, 2, 7, 10],3), ([0, 1, 2, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],8), ([1],8), ([2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1016, 1848, 1984, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C063

namespace C064

def rows : Rows := [1912, 4024, 4032, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 5] [([0],5), ([1],5), ([0, 1, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6, 7] [([0],6), ([1],7), ([0, 6],2), ([0, 2, 6],7), ([0, 1, 2, 6, 7],1), ([0, 1, 2, 6, 7],3), ([0, 1, 2, 6, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],8), ([1],8), ([2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 2, 10] [([1],10), ([2],10), ([1, 2, 10],1), ([1, 2, 10],3), ([1, 2, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [888, 1976, 1984, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C064

namespace C065

def rows : Rows := [2040, 3864, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 5] [([0],5), ([2],5), ([0, 2, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 6] [([0],6), ([2],6), ([0, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7, 10] [([0],7), ([1],10), ([0, 7],2), ([0, 2, 7],10), ([0, 1, 2, 7, 10],1), ([0, 1, 2, 7, 10],3), ([0, 1, 2, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],8), ([1],8), ([2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1016, 1816, 2016, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C065

namespace C066

def rows : Rows := [3960, 1944, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 5] [([0],5), ([2],5), ([0, 2, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 6] [([0],6), ([2],6), ([0, 2, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 7, 10] [([0],10), ([1],7), ([1, 7],2), ([1, 2, 7],10), ([0, 1, 2, 7, 10],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],8), ([1],8), ([2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [1912, 920, 2016, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C066

namespace C067

def rows : Rows := [1912, 3976, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 4] [([0],4), ([2],4), ([0, 2, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 5] [([0],5), ([2],5), ([0, 2, 5],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 6, 7] [([0],6), ([1],7), ([0, 6],2), ([0, 2, 6],7), ([0, 1, 2, 6, 7],1), ([0, 1, 2, 6, 7],3), ([0, 1, 2, 6, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],8), ([1],8), ([2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 2, 10] [([1],10), ([2],10), ([1, 2, 10],1), ([1, 2, 10],3), ([1, 2, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [888, 1928, 2032, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C067

namespace C068

def rows : Rows := [1848, 4040, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 4] [([0],4), ([2],4), ([0, 2, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 5, 6] [([0],5), ([1],6), ([0, 5],2), ([0, 2, 5],6), ([0, 1, 2, 5, 6],1), ([0, 1, 2, 5, 6],3), ([0, 1, 2, 5, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 2, 7] [([1],7), ([2],7), ([1, 2, 7],1), ([1, 2, 7],3), ([1, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],8), ([1],8), ([2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [1, 2, 10] [([1],10), ([2],10), ([1, 2, 10],1), ([1, 2, 10],3), ([1, 2, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [824, 1992, 2032, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C068

namespace C069

def rows : Rows := [4088, 1848, 4032, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def mark : Fin 12 := 9

private def charts : List CategoricalPiece := [
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 4] [([0],4), ([1],4), ([0, 1, 4],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 5, 6] [([1],5), ([2],6), ([1, 5],0), ([0, 1, 5],6), ([0, 1, 2, 5, 6],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 7] [([0],7), ([2],7), ([0, 2, 7],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 8] [([0],8), ([1],8), ([2],8), ([0, 1, 2, 8],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 1, 2, 3, 9] [([0],3), ([1],3), ([2],9), ([0, 1, 3],9), ([0, 1, 2, 3, 9],0)],
  TwelveDeepSevenEndpoints.piece 11 [0, 2, 10] [([0],10), ([2],10), ([0, 2, 10],0)]
]

theorem denied (ord : StrictOrder 12 rows) :
    ¬ HasAtlasProfile (ofRows ord mark) 7 2 7 1 := by
  let target : StrictOrder 11 [2040, 824, 1984, 512, 0, 0, 0, 0, 0, 0, 0] := orderCheck_sound (by decide +kernel)
  exact reject_low_survivor ord target (mark := mark) (by decide +kernel) (d := 6)
    (by decide) (checkCategoricalPieces_sound target (pieces := charts) (by decide +kernel))

def entry : OneMiddleExclusion := ⟨rows,mark,denied⟩

#print axioms entry

end C069

def caseGroup06 : List OneMiddleExclusion := [C060.entry, C061.entry, C062.entry, C063.entry, C064.entry, C065.entry, C066.entry, C067.entry, C068.entry, C069.entry]

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame.OneMiddleBank
