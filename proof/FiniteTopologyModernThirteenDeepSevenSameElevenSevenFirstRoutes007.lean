module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0168

def targetRow : Rows := [1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 158⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 158⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[158]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 158) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 158) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 158) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 158) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 158) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 62) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexLeft modelLeaf04Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 158 := by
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

end Chunk0168

namespace Chunk0169

def targetRow : Rows := [1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 159⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 159⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 159⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 3, 2, 6, 7, 5, 4, 8, 9, 10, 11]⟩, 159⟩, #v[0, 1, 3, 2, 7, 6, 4, 5, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 159⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 159⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 159⟩, #v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 3, 2, 6, 7, 5, 4, 9, 8, 10, 11]⟩, 159⟩, #v[1, 0, 3, 2, 7, 6, 4, 5, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[159]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 159) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 159) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 159) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 159) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 159) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 63) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexLeft modelLeaf04Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 159 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0169

namespace Chunk0170

def targetRow : Rows := [1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 160⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 160⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 160⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 160⟩, #v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[160]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 160) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 160) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 160) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 160) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 160) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 64) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 32) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 160 := by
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

end Chunk0170

namespace Chunk0171

def targetRow : Rows := [1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 80]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 161⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 161⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 161⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 161⟩, #v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 161⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 161⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 161⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[1, 0, 2, 3, 5, 4, 7, 6, 9, 8, 10, 11]⟩, 161⟩, #v[1, 0, 2, 3, 5, 4, 7, 6, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[161]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 161) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 161) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 161) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 161) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 161) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 65) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 33) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 161 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0171

namespace Chunk0172

def targetRow : Rows := [1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 162⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 162⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 162⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 1, 3, 2, 7, 6, 4, 5, 8, 9, 10, 11]⟩, 162⟩, #v[0, 1, 3, 2, 6, 7, 5, 4, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 162⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 162⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 162⟩, #v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[1, 0, 3, 2, 7, 6, 4, 5, 9, 8, 10, 11]⟩, 162⟩, #v[1, 0, 3, 2, 6, 7, 5, 4, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[162]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 162) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 162) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 162) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 162) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 162) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 66) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 34) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 162 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0172

namespace Chunk0173

def targetRow : Rows := [1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 163⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 163⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[163]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 163) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 163) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 163) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 163) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 163) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 67) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 35) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 163 := by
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

end Chunk0173

namespace Chunk0174

def targetRow : Rows := [1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 164⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 164⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[164]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 164) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 164) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 164) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 164) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 164) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 68) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 36) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 164 := by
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

end Chunk0174

namespace Chunk0175

def targetRow : Rows := [1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 528]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 165⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 165⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 165⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 3, 2, 6, 7, 5, 4, 8, 9, 10, 11]⟩, 165⟩, #v[0, 1, 3, 2, 7, 6, 4, 5, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 165⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 165⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 165⟩, #v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[1, 0, 3, 2, 6, 7, 5, 4, 9, 8, 10, 11]⟩, 165⟩, #v[1, 0, 3, 2, 7, 6, 4, 5, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[165]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 165) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 165) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 165) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 165) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 165) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 69) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 37) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 165 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0175

namespace Chunk0176

def targetRow : Rows := [1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 560]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 166⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 166⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 166⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 166⟩, #v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[166]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 166) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 166) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 166) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 166) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 166) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 70) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 38) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 166 := by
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

end Chunk0176

namespace Chunk0177

def targetRow : Rows := [1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 592]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 167⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 167⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 167⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 167⟩, #v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 167⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 167⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 167⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[1, 0, 2, 3, 5, 4, 7, 6, 9, 8, 10, 11]⟩, 167⟩, #v[1, 0, 2, 3, 5, 4, 7, 6, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[167]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 167) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 167) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 167) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 167) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 167) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 71) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 39) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 167 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0177

namespace Chunk0178

def targetRow : Rows := [1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 624]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 168⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 168⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 168⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 1, 3, 2, 7, 6, 4, 5, 8, 9, 10, 11]⟩, 168⟩, #v[0, 1, 3, 2, 6, 7, 5, 4, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 168⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 168⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 168⟩, #v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[1, 0, 3, 2, 7, 6, 4, 5, 9, 8, 10, 11]⟩, 168⟩, #v[1, 0, 3, 2, 6, 7, 5, 4, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[168]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 168) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 168) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 168) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 168) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 168) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 72) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 40) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 168 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0178

namespace Chunk0179

def targetRow : Rows := [1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 752]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 169⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 169⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[169]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 169) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 169) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 169) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 169) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 169) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 73) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 41) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 169 := by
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

end Chunk0179

namespace Chunk0180

def targetRow : Rows := [1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 170⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 170⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[170]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 170) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 170) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 170) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 170) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 170) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 74) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 42) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 170 := by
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

end Chunk0180

namespace Chunk0181

def targetRow : Rows := [1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1040]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 171⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 171⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 171⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 3, 2, 6, 7, 5, 4, 8, 9, 10, 11]⟩, 171⟩, #v[0, 1, 3, 2, 7, 6, 4, 5, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 171⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 171⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 171⟩, #v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[1, 0, 3, 2, 6, 7, 5, 4, 9, 8, 10, 11]⟩, 171⟩, #v[1, 0, 3, 2, 7, 6, 4, 5, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[171]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 171) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 171) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 171) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 171) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 171) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 75) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 43) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 171 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0181

namespace Chunk0182

def targetRow : Rows := [1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1072]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 172⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 172⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 172⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 172⟩, #v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[172]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 172) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 172) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 172) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 172) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 172) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 76) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 44) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 172 := by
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

end Chunk0182

namespace Chunk0183

def targetRow : Rows := [1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1104]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 173⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 173⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 173⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 173⟩, #v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 173⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 173⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 173⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[1, 0, 2, 3, 5, 4, 7, 6, 9, 8, 10, 11]⟩, 173⟩, #v[1, 0, 2, 3, 5, 4, 7, 6, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[173]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 173) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 173) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 173) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 173) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 173) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 77) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 45) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 173 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0183

namespace Chunk0184

def targetRow : Rows := [1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1136]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 174⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 174⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 174⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 1, 3, 2, 7, 6, 4, 5, 8, 9, 10, 11]⟩, 174⟩, #v[0, 1, 3, 2, 6, 7, 5, 4, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 174⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 174⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 174⟩, #v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[1, 0, 3, 2, 7, 6, 4, 5, 9, 8, 10, 11]⟩, 174⟩, #v[1, 0, 3, 2, 6, 7, 5, 4, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[174]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 174) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 174) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 174) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 174) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 174) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 78) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 46) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 174 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0184

namespace Chunk0185

def targetRow : Rows := [1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1264]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 175⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 175⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[175]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 175) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 175) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 175) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 175) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 175) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 79) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 47) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 175 := by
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

end Chunk0185

namespace Chunk0186

def targetRow : Rows := [1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1536]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 176⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 176⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[176]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 176) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 176) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 176) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 176) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 176) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 80) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 48) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 176 := by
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

end Chunk0186

namespace Chunk0187

def targetRow : Rows := [1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1552]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 177⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 177⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 177⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 3, 2, 6, 7, 5, 4, 8, 9, 10, 11]⟩, 177⟩, #v[0, 1, 3, 2, 7, 6, 4, 5, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 177⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 177⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 177⟩, #v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[1, 0, 3, 2, 6, 7, 5, 4, 9, 8, 10, 11]⟩, 177⟩, #v[1, 0, 3, 2, 7, 6, 4, 5, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[177]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 177) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 177) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 177) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 177) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 177) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 81) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 49) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 177 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0187

namespace Chunk0188

def targetRow : Rows := [1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1584]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 178⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 178⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 178⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 178⟩, #v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[178]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 178) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 178) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 178) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 178) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 178) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 82) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 50) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 178 := by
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

end Chunk0188

namespace Chunk0189

def targetRow : Rows := [1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1616]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 179⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 179⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 179⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 179⟩, #v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 179⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 179⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 179⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[1, 0, 2, 3, 5, 4, 7, 6, 9, 8, 10, 11]⟩, 179⟩, #v[1, 0, 2, 3, 5, 4, 7, 6, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[179]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 179) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 179) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 179) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 179) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 179) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 83) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 51) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 179 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0189

namespace Chunk0190

def targetRow : Rows := [1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1648]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 180⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 180⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 180⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[0, 1, 3, 2, 7, 6, 4, 5, 8, 9, 10, 11]⟩, 180⟩, #v[0, 1, 3, 2, 6, 7, 5, 4, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 180⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 180⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 180⟩, #v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[1, 0, 3, 2, 7, 6, 4, 5, 9, 8, 10, 11]⟩, 180⟩, #v[1, 0, 3, 2, 6, 7, 5, 4, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[180]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 180) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 180) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 180) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 180) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 180) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 84) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 52) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 180 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0190

namespace Chunk0191

def targetRow : Rows := [1520, 3824, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 181⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 181⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1520, 3824, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 181⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1520, 3824, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 3, 2, 7, 6, 4, 5, 8, 9, 10, 11]⟩, 181⟩, #v[0, 1, 3, 2, 6, 7, 5, 4, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 181⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 181⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[3568, 1776, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 181⟩, #v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[3568, 1776, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 0, 3, 2, 7, 6, 4, 5, 9, 8, 10, 11]⟩, 181⟩, #v[1, 0, 3, 2, 6, 7, 5, 4, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[181]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 181) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 181) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 181) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 181) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 181) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 85) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 53) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 181 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0191

#print axioms Chunk0168.target_located
#print axioms Chunk0168.route_verified
#print axioms Chunk0169.target_located
#print axioms Chunk0169.route_verified
#print axioms Chunk0170.target_located
#print axioms Chunk0170.route_verified
#print axioms Chunk0171.target_located
#print axioms Chunk0171.route_verified
#print axioms Chunk0172.target_located
#print axioms Chunk0172.route_verified
#print axioms Chunk0173.target_located
#print axioms Chunk0173.route_verified
#print axioms Chunk0174.target_located
#print axioms Chunk0174.route_verified
#print axioms Chunk0175.target_located
#print axioms Chunk0175.route_verified
#print axioms Chunk0176.target_located
#print axioms Chunk0176.route_verified
#print axioms Chunk0177.target_located
#print axioms Chunk0177.route_verified
#print axioms Chunk0178.target_located
#print axioms Chunk0178.route_verified
#print axioms Chunk0179.target_located
#print axioms Chunk0179.route_verified
#print axioms Chunk0180.target_located
#print axioms Chunk0180.route_verified
#print axioms Chunk0181.target_located
#print axioms Chunk0181.route_verified
#print axioms Chunk0182.target_located
#print axioms Chunk0182.route_verified
#print axioms Chunk0183.target_located
#print axioms Chunk0183.route_verified
#print axioms Chunk0184.target_located
#print axioms Chunk0184.route_verified
#print axioms Chunk0185.target_located
#print axioms Chunk0185.route_verified
#print axioms Chunk0186.target_located
#print axioms Chunk0186.route_verified
#print axioms Chunk0187.target_located
#print axioms Chunk0187.route_verified
#print axioms Chunk0188.target_located
#print axioms Chunk0188.route_verified
#print axioms Chunk0189.target_located
#print axioms Chunk0189.route_verified
#print axioms Chunk0190.target_located
#print axioms Chunk0190.route_verified
#print axioms Chunk0191.target_located
#print axioms Chunk0191.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
