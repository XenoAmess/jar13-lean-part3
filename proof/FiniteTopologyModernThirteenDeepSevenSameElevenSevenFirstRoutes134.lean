module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk3216

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1552]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2903⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2903⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2903⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2903]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2903) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1239) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 407) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 407) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 215) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 119) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 55) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2903 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk3216

namespace Chunk3217

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1584]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2904⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2904⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2904⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2904]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2904) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1240) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 408) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 408) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 216) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 120) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 56) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2904 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk3217

namespace Chunk3218

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1648]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2905⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2905]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2905) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1241) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 409) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 409) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 217) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 121) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 57) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2905 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk3218

namespace Chunk3219

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1664]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2906⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2906⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2906]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2906) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1242) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 410) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 410) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 218) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 122) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 58) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2906 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk3219

namespace Chunk3220

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1680]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2907⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2907⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2907⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2907⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 2, 1, 3, 5, 4, 6, 8, 7, 9, 10, 11]⟩, 2907⟩, #v[0, 2, 1, 3, 5, 4, 6, 8, 7, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 2, 1, 3, 5, 6, 4, 8, 7, 9, 10, 11]⟩, 2907⟩, #v[0, 2, 1, 3, 6, 4, 5, 8, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2907]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2907) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1243) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 411) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 411) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 219) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 123) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2907 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk3220

namespace Chunk3221

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1712]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2908⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2908⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2908⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2908⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[0, 2, 1, 3, 4, 6, 5, 8, 7, 9, 10, 11]⟩, 2908⟩, #v[0, 2, 1, 3, 4, 6, 5, 8, 7, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[0, 2, 1, 3, 6, 4, 5, 8, 7, 9, 10, 11]⟩, 2908⟩, #v[0, 2, 1, 3, 5, 6, 4, 8, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2908]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2908) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1244) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 412) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 412) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 220) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 124) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 60) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2908 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk3221

namespace Chunk3222

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1776]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1776], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2909⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1904], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2909⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2909]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2909) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1245) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 413) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 413) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 221) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 125) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 61) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2909 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk3222

namespace Chunk3223

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1920]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2910⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2910]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2910) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1246) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 414) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 414) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 222) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 126) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 62) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2910 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk3223

namespace Chunk3224

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1936]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1936], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2911⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2911⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2911⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2911]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2911) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1247) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 415) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 415) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 223) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 127) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 63) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2911 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk3224

namespace Chunk3225

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1968]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1968], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2912⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 2000], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2912⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 2016], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2912⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2912]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2912) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1248) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 416) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 0) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 0) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexLeft modelLeaf91Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2912 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk3225

namespace Chunk3226

def targetRow : Rows := [4080, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2913⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2913⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2913]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2913) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1249) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 417) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 1) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 1) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexLeft modelLeaf91Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2913 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk3226

namespace Chunk3227

def targetRow : Rows := [4080, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2914⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2914⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2914]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2914) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1250) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 418) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 2) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 2) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexLeft modelLeaf91Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2914 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk3227

namespace Chunk3228

def targetRow : Rows := [4080, 1776, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2915⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 3888, 4032, 0, 0, 0, 0, 2048, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10, 8]⟩, 2915⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10, 8])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2915]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2915) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1251) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 419) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 3) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 3) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexLeft modelLeaf91Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2915 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk3228

namespace Chunk3229

def targetRow : Rows := [4080, 1776, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2916⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2916⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2916]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2916) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1252) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 420) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 4) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 4) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexLeft modelLeaf91Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2916 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk3229

namespace Chunk3230

def targetRow : Rows := [4080, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2917⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2917⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2917⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 3824, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2917⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 3824, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 2, 1, 3, 5, 4, 6, 8, 7, 9, 10, 11]⟩, 2917⟩, #v[0, 2, 1, 3, 5, 4, 6, 8, 7, 9, 10, 11]), (⟨[4080, 3824, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 2, 1, 3, 5, 6, 4, 8, 7, 9, 10, 11]⟩, 2917⟩, #v[0, 2, 1, 3, 6, 4, 5, 8, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2917]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2917) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1253) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 421) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 5) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 5) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexLeft modelLeaf91Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2917 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk3230

namespace Chunk3231

def targetRow : Rows := [4080, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2918⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 3824, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2918⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2918]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2918) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1254) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 422) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 6) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 6) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexLeft modelLeaf91Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2918 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk3231

namespace Chunk3232

def targetRow : Rows := [4080, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2919⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2919⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 3824, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2919⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 3824, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 10, 9, 11]⟩, 2919⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2919]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2919) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1255) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 423) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 7) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 7) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexLeft modelLeaf91Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2919 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk3232

namespace Chunk3233

def targetRow : Rows := [4080, 1776, 3952, 3968, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 3952, 3968, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2920⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 3952, 3968, 0, 0, 0, 0, 2048, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10, 8]⟩, 2920⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10, 8]), (⟨[4080, 3824, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2920⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 3824, 1904, 3968, 0, 0, 0, 2048, 0, 0, 0, 0], ⟨#v[0, 2, 1, 3, 4, 5, 6, 11, 7, 9, 10, 8]⟩, 2920⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 11, 9, 10, 7])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2920]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2920) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1256) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 424) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 8) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 8) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexLeft modelLeaf91Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2920 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk3233

namespace Chunk3234

def targetRow : Rows := [4080, 1776, 3952, 3968, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 3952, 3968, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2921⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 3952, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2921⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 3824, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2921⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 3824, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 10, 9, 11]⟩, 2921⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2921]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2921) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1257) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 425) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 9) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 9) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexLeft modelLeaf91Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2921 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk3234

namespace Chunk3235

def targetRow : Rows := [4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2922⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2922]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2922) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1258) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 426) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 10) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 10) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexLeft modelLeaf91Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2922 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk3235

namespace Chunk3236

def targetRow : Rows := [4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2923⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2923⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2923]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2923) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1259) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 427) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 11) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 11) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexLeft modelLeaf91Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2923 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk3236

namespace Chunk3237

def targetRow : Rows := [4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2924⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2924]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2924) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1260) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 428) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 12) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 12) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexLeft modelLeaf91Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2924 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk3237

namespace Chunk3238

def targetRow : Rows := [4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2925⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2925⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2925]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2925) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1261) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 429) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 13) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 13) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexLeft modelLeaf91Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2925 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk3238

namespace Chunk3239

def targetRow : Rows := [4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 80]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2926⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2926⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2926⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 2926⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2926]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2926) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1262) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 430) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 14) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 14) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexLeft modelLeaf91Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2926 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl
  all_goals rfl

theorem verified : pairs.all (fun pair => pair.1.checkWithInverse targetRow pair.2) = true := by
  decide +kernel

theorem route_verified (row : OrdinaryRoute 12) (inside : row ∈ rows) :
    row.check models.toArray = true := by
  have atTarget := rows_target row inside
  obtain ⟨pair,included,rfl⟩ := List.mem_map.mp inside
  have verifiedPair := List.all_eq_true.mp verified pair included
  have own := OrdinaryRoute.correct_of_inverse_checked verifiedPair
  simp only [OrdinaryRoute.check,List.getElem?_toArray,atTarget,target_located]
  exact decide_eq_true own
def checked (_ : Unit) : Array {route : OrdinaryRoute 12 // route.check models.toArray = true} :=
  (rows.attach.map fun row => ⟨row.val,route_verified row.val row.property⟩).toArray

end Chunk3239

#print axioms Chunk3216.target_located
#print axioms Chunk3216.route_verified
#print axioms Chunk3217.target_located
#print axioms Chunk3217.route_verified
#print axioms Chunk3218.target_located
#print axioms Chunk3218.route_verified
#print axioms Chunk3219.target_located
#print axioms Chunk3219.route_verified
#print axioms Chunk3220.target_located
#print axioms Chunk3220.route_verified
#print axioms Chunk3221.target_located
#print axioms Chunk3221.route_verified
#print axioms Chunk3222.target_located
#print axioms Chunk3222.route_verified
#print axioms Chunk3223.target_located
#print axioms Chunk3223.route_verified
#print axioms Chunk3224.target_located
#print axioms Chunk3224.route_verified
#print axioms Chunk3225.target_located
#print axioms Chunk3225.route_verified
#print axioms Chunk3226.target_located
#print axioms Chunk3226.route_verified
#print axioms Chunk3227.target_located
#print axioms Chunk3227.route_verified
#print axioms Chunk3228.target_located
#print axioms Chunk3228.route_verified
#print axioms Chunk3229.target_located
#print axioms Chunk3229.route_verified
#print axioms Chunk3230.target_located
#print axioms Chunk3230.route_verified
#print axioms Chunk3231.target_located
#print axioms Chunk3231.route_verified
#print axioms Chunk3232.target_located
#print axioms Chunk3232.route_verified
#print axioms Chunk3233.target_located
#print axioms Chunk3233.route_verified
#print axioms Chunk3234.target_located
#print axioms Chunk3234.route_verified
#print axioms Chunk3235.target_located
#print axioms Chunk3235.route_verified
#print axioms Chunk3236.target_located
#print axioms Chunk3236.route_verified
#print axioms Chunk3237.target_located
#print axioms Chunk3237.route_verified
#print axioms Chunk3238.target_located
#print axioms Chunk3238.route_verified
#print axioms Chunk3239.target_located
#print axioms Chunk3239.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
