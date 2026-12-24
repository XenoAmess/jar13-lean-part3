module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0216

def targetRow : Rows := [1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 1728]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 206⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 206⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 206⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[206]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 206) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 206) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 206) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 206) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 14) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 206 := by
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

end Chunk0216

namespace Chunk0217

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 207⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 207⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 207⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[207]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 207) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 207) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 207) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 207) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 15) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 207 := by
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

end Chunk0217

namespace Chunk0218

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 208⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 208⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 208⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 208⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 208⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[2, 0, 1, 3, 5, 4, 7, 8, 6, 9, 10, 11]⟩, 208⟩, #v[1, 2, 0, 3, 5, 4, 8, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[208]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 208) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 208) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 208) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 208) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 16) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 208 := by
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

end Chunk0218

namespace Chunk0219

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 209⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 209⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 209⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[209]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 209) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 209) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 209) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 209) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 17) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 209 := by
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

end Chunk0219

namespace Chunk0220

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 210⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 210⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 210⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 210⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 210⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10, 11]⟩, 210⟩, #v[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[210]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 210) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 210) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 210) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 210) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 18) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 210 := by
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

end Chunk0220

namespace Chunk0221

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 144]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 211⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 211⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 211⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11]⟩, 211⟩, #v[1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 211⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 211⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 211⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[1, 2, 0, 3, 5, 4, 8, 6, 7, 9, 10, 11]⟩, 211⟩, #v[2, 0, 1, 3, 5, 4, 7, 8, 6, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 211⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[2, 0, 1, 3, 5, 4, 7, 8, 6, 9, 10, 11]⟩, 211⟩, #v[1, 2, 0, 3, 5, 4, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10, 11]⟩, 211⟩, #v[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[2, 1, 0, 3, 5, 4, 8, 7, 6, 9, 10, 11]⟩, 211⟩, #v[2, 1, 0, 3, 5, 4, 8, 7, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[211]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 211) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 211) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 211) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 211) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 19) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 211 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0221

namespace Chunk0222

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 176]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 212⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 212⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 212⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 212⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 212⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10, 11]⟩, 212⟩, #v[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[212]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 212) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 212) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 212) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 212) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 20) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 212 := by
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

end Chunk0222

namespace Chunk0223

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 384]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 213⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 213⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 213⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[213]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 213) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 213) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 213) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 213) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 21) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 213 := by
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

end Chunk0223

namespace Chunk0224

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 400]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 214⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 214⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 214⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 214⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 214⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[2, 0, 1, 3, 5, 4, 7, 8, 6, 9, 10, 11]⟩, 214⟩, #v[1, 2, 0, 3, 5, 4, 8, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[214]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 214) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 214) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 214) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 214) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 22) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 214 := by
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

end Chunk0224

namespace Chunk0225

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 432]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 215⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 215⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 215⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[215]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 215) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 215) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 215) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 215) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 23) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 215 := by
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

end Chunk0225

namespace Chunk0226

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 216⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 216⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 216⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 216⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 216⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 10, 9, 11]⟩, 216⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[216]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 216) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 216) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 216) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 216) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 24) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 216 := by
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

end Chunk0226

namespace Chunk0227

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 528]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 217⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 217⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 217⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 217⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 217⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 217⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 217⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 10, 9, 11]⟩, 217⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 10, 9, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 217⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[2, 0, 1, 3, 5, 4, 7, 8, 6, 9, 10, 11]⟩, 217⟩, #v[1, 2, 0, 3, 5, 4, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 10, 9, 11]⟩, 217⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 10, 9, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[2, 0, 1, 3, 5, 4, 7, 8, 6, 10, 9, 11]⟩, 217⟩, #v[1, 2, 0, 3, 5, 4, 8, 6, 7, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[217]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 217) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 217) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 217) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 217) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 25) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 217 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0227

namespace Chunk0228

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 560]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 218⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 218⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 218⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 218⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 218⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 10, 9, 11]⟩, 218⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[218]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 218) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 218) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 218) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 218) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 26) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 218 := by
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

end Chunk0228

namespace Chunk0229

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 640]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 219⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 219⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 219⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11]⟩, 219⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 219⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 219⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 219⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[1, 2, 0, 3, 4, 5, 8, 6, 7, 10, 9, 11]⟩, 219⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 6, 10, 9, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 219⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10, 11]⟩, 219⟩, #v[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 10, 9, 11]⟩, 219⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 10, 9, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[2, 1, 0, 3, 4, 5, 8, 7, 6, 10, 9, 11]⟩, 219⟩, #v[2, 1, 0, 3, 4, 5, 8, 7, 6, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[219]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 219) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 219) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 219) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 219) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 27) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 219 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0229

namespace Chunk0230

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 656]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 220⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 220⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 220⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11]⟩, 220⟩, #v[1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 220⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 220⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11]⟩, 220⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[1, 0, 2, 3, 5, 4, 6, 8, 7, 10, 9, 11]⟩, 220⟩, #v[1, 0, 2, 3, 5, 4, 6, 8, 7, 10, 9, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 220⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 220⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 220⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[1, 2, 0, 3, 5, 4, 8, 6, 7, 9, 10, 11]⟩, 220⟩, #v[2, 0, 1, 3, 5, 4, 7, 8, 6, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 220⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 10, 9, 11]⟩, 220⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 10, 9, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[1, 2, 0, 3, 4, 5, 8, 6, 7, 10, 9, 11]⟩, 220⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 6, 10, 9, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[1, 2, 0, 3, 5, 4, 8, 6, 7, 10, 9, 11]⟩, 220⟩, #v[2, 0, 1, 3, 5, 4, 7, 8, 6, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[220]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 220) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 220) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 220) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 220) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 28) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 220 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0230

namespace Chunk0231

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 656]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 220⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[2, 0, 1, 3, 5, 4, 7, 8, 6, 9, 10, 11]⟩, 220⟩, #v[1, 2, 0, 3, 5, 4, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10, 11]⟩, 220⟩, #v[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[2, 1, 0, 3, 5, 4, 8, 7, 6, 9, 10, 11]⟩, 220⟩, #v[2, 1, 0, 3, 5, 4, 8, 7, 6, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 10, 9, 11]⟩, 220⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 10, 9, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[2, 0, 1, 3, 5, 4, 7, 8, 6, 10, 9, 11]⟩, 220⟩, #v[1, 2, 0, 3, 5, 4, 8, 6, 7, 10, 9, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[2, 1, 0, 3, 4, 5, 8, 7, 6, 10, 9, 11]⟩, 220⟩, #v[2, 1, 0, 3, 4, 5, 8, 7, 6, 10, 9, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[2, 1, 0, 3, 5, 4, 8, 7, 6, 10, 9, 11]⟩, 220⟩, #v[2, 1, 0, 3, 5, 4, 8, 7, 6, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[220]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 220) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 220) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 220) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 220) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 28) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 220 := by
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

end Chunk0231

namespace Chunk0232

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 688]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 221⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 221⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 221⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11]⟩, 221⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 221⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 221⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 221⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[1, 2, 0, 3, 4, 5, 8, 6, 7, 10, 9, 11]⟩, 221⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 6, 10, 9, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 221⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10, 11]⟩, 221⟩, #v[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 10, 9, 11]⟩, 221⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 10, 9, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[2, 1, 0, 3, 4, 5, 8, 7, 6, 10, 9, 11]⟩, 221⟩, #v[2, 1, 0, 3, 4, 5, 8, 7, 6, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[221]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 221) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 221) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 221) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 221) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 29) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 221 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0232

namespace Chunk0233

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 896]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 222⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 222⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 222⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 222⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 222⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 10, 9, 11]⟩, 222⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[222]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 222) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 222) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 222) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 222) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 30) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 222 := by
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

end Chunk0233

namespace Chunk0234

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 912]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 223⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 223⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 223⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 223⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 223⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 223⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 223⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 10, 9, 11]⟩, 223⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 10, 9, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 223⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[2, 0, 1, 3, 5, 4, 7, 8, 6, 9, 10, 11]⟩, 223⟩, #v[1, 2, 0, 3, 5, 4, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 10, 9, 11]⟩, 223⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 10, 9, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[2, 0, 1, 3, 5, 4, 7, 8, 6, 10, 9, 11]⟩, 223⟩, #v[1, 2, 0, 3, 5, 4, 8, 6, 7, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[223]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 223) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 223) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 223) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 223) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 31) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 223 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0234

namespace Chunk0235

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 944]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 224⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 224⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 224⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 224⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 224⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 10, 9, 11]⟩, 224⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[224]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 224) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 224) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 224) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 224) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 32) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 32) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 224 := by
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

end Chunk0235

namespace Chunk0236

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1536]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 225⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 225⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 225⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[225]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 225) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 225) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 225) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 225) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 33) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 33) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 225 := by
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

end Chunk0236

namespace Chunk0237

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1552]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 226⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 226⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 226⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 226⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 226⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[2, 0, 1, 3, 5, 4, 7, 8, 6, 9, 10, 11]⟩, 226⟩, #v[1, 2, 0, 3, 5, 4, 8, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[226]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 226) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 226) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 226) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 226) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 34) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 34) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 226 := by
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

end Chunk0237

namespace Chunk0238

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1584]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 227⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 227⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 227⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[227]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 227) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 227) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 227) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 227) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 35) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 35) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 227 := by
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

end Chunk0238

namespace Chunk0239

def targetRow : Rows := [1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1664]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 228⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 228⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 228⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 228⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 228⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10, 11]⟩, 228⟩, #v[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[228]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 228) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 228) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 228) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 228) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 36) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 36) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 228 := by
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

end Chunk0239

#print axioms Chunk0216.target_located
#print axioms Chunk0216.route_verified
#print axioms Chunk0217.target_located
#print axioms Chunk0217.route_verified
#print axioms Chunk0218.target_located
#print axioms Chunk0218.route_verified
#print axioms Chunk0219.target_located
#print axioms Chunk0219.route_verified
#print axioms Chunk0220.target_located
#print axioms Chunk0220.route_verified
#print axioms Chunk0221.target_located
#print axioms Chunk0221.route_verified
#print axioms Chunk0222.target_located
#print axioms Chunk0222.route_verified
#print axioms Chunk0223.target_located
#print axioms Chunk0223.route_verified
#print axioms Chunk0224.target_located
#print axioms Chunk0224.route_verified
#print axioms Chunk0225.target_located
#print axioms Chunk0225.route_verified
#print axioms Chunk0226.target_located
#print axioms Chunk0226.route_verified
#print axioms Chunk0227.target_located
#print axioms Chunk0227.route_verified
#print axioms Chunk0228.target_located
#print axioms Chunk0228.route_verified
#print axioms Chunk0229.target_located
#print axioms Chunk0229.route_verified
#print axioms Chunk0230.target_located
#print axioms Chunk0230.route_verified
#print axioms Chunk0231.target_located
#print axioms Chunk0231.route_verified
#print axioms Chunk0232.target_located
#print axioms Chunk0232.route_verified
#print axioms Chunk0233.target_located
#print axioms Chunk0233.route_verified
#print axioms Chunk0234.target_located
#print axioms Chunk0234.route_verified
#print axioms Chunk0235.target_located
#print axioms Chunk0235.route_verified
#print axioms Chunk0236.target_located
#print axioms Chunk0236.route_verified
#print axioms Chunk0237.target_located
#print axioms Chunk0237.route_verified
#print axioms Chunk0238.target_located
#print axioms Chunk0238.route_verified
#print axioms Chunk0239.target_located
#print axioms Chunk0239.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
