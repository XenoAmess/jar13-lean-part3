module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0360

def targetRow : Rows := [2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1264]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 336⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 336⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 336⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 336⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 336⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 336⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 10, 9, 11]⟩, 336⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[0, 2, 1, 3, 4, 5, 8, 6, 7, 10, 9, 11]⟩, 336⟩, #v[0, 2, 1, 3, 4, 5, 7, 8, 6, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[0, 2, 1, 3, 4, 8, 5, 6, 7, 10, 9, 11]⟩, 336⟩, #v[0, 2, 1, 3, 4, 6, 7, 8, 5, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[0, 2, 1, 3, 8, 4, 5, 6, 7, 10, 9, 11]⟩, 336⟩, #v[0, 2, 1, 3, 5, 6, 7, 8, 4, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[336]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 336) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 336) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 336) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 336) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 144) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 48) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 48) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 336 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0360

namespace Chunk0361

def targetRow : Rows := [2032, 1008, 3568, 3584, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1008, 3568, 3584, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 337⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 3056, 1520, 3584, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 337⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[337]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 337) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 337) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 337) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 337) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 145) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 49) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 49) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 337 := by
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

end Chunk0361

namespace Chunk0362

def targetRow : Rows := [2032, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 338⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 338⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 338⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2032, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 3, 2, 6, 7, 5, 4, 8, 9, 10, 11]⟩, 338⟩, #v[0, 1, 3, 2, 7, 6, 4, 5, 8, 9, 10, 11]), (⟨[2032, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 338⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[2032, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 5, 4, 10, 11]⟩, 338⟩, #v[0, 2, 3, 1, 9, 8, 4, 5, 6, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[338]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 338) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 338) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 338) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 338) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 146) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 50) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 50) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 338 := by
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

end Chunk0362

namespace Chunk0363

def targetRow : Rows := [2032, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 339⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[339]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 339) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 339) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 339) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 339) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 147) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 51) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 51) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 339 := by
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

end Chunk0363

namespace Chunk0364

def targetRow : Rows := [2032, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1266]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1266], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 340⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1844], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 340⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[2032, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1992], ⟨#v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 340⟩, #v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[0, 2, 3, 11, 8, 9, 4, 5, 6, 7, 10, 1]⟩, 340⟩, #v[0, 11, 1, 2, 6, 7, 8, 9, 4, 5, 10, 3]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[0, 2, 11, 3, 4, 5, 8, 9, 6, 7, 10, 1]⟩, 340⟩, #v[0, 11, 1, 3, 4, 5, 8, 9, 6, 7, 10, 2]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]⟩, 340⟩, #v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[340]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 340) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 340) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 340) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 340) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 148) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 52) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 52) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 340 := by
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

end Chunk0364

namespace Chunk0365

def targetRow : Rows := [2032, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 2033]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 2033], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 341⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 2032], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 341⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[341]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 341) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 341) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 341) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 341) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 149) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 53) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 53) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 341 := by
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

end Chunk0365

namespace Chunk0366

def targetRow : Rows := [2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 342⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 342⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 342⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[342]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 342) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 342) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 342) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 342) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 150) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 54) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 54) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 342 := by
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

end Chunk0366

namespace Chunk0367

def targetRow : Rows := [2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 343⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 343⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 343⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 7, 6, 10, 11]⟩, 343⟩, #v[0, 2, 1, 3, 4, 5, 9, 8, 6, 7, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 343⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 3, 2, 7, 6, 4, 5, 8, 9, 10, 11]⟩, 343⟩, #v[0, 1, 3, 2, 6, 7, 5, 4, 8, 9, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 343⟩, #v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 2, 3, 1, 8, 9, 4, 5, 7, 6, 10, 11]⟩, 343⟩, #v[0, 3, 1, 2, 6, 7, 9, 8, 4, 5, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 343⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 3, 1, 2, 7, 6, 8, 9, 4, 5, 10, 11]⟩, 343⟩, #v[0, 2, 3, 1, 8, 9, 5, 4, 6, 7, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 3, 2, 1, 8, 9, 6, 7, 4, 5, 10, 11]⟩, 343⟩, #v[0, 3, 2, 1, 8, 9, 6, 7, 4, 5, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 3, 2, 1, 8, 9, 7, 6, 4, 5, 10, 11]⟩, 343⟩, #v[0, 3, 2, 1, 8, 9, 7, 6, 4, 5, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[343]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 343) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 343) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 343) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 343) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 151) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 55) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 55) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 343 := by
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

end Chunk0367

namespace Chunk0368

def targetRow : Rows := [2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 192]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 344⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 344⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 344⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 344⟩, #v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 344⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 3, 2, 1, 8, 9, 6, 7, 4, 5, 10, 11]⟩, 344⟩, #v[0, 3, 2, 1, 8, 9, 6, 7, 4, 5, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[344]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 344) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 344) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 344) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 344) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 152) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 56) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 56) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 344 := by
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

end Chunk0368

namespace Chunk0369

def targetRow : Rows := [2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 320]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 345⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 345⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 345⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 345⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 345⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 1, 3, 2, 7, 6, 4, 5, 8, 9, 10, 11]⟩, 345⟩, #v[0, 1, 3, 2, 6, 7, 5, 4, 8, 9, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 345⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 1, 3, 2, 7, 6, 4, 5, 9, 8, 10, 11]⟩, 345⟩, #v[0, 1, 3, 2, 6, 7, 5, 4, 9, 8, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 345⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 3, 1, 2, 7, 6, 8, 9, 4, 5, 10, 11]⟩, 345⟩, #v[0, 2, 3, 1, 8, 9, 5, 4, 6, 7, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 3, 1, 2, 6, 7, 9, 8, 4, 5, 10, 11]⟩, 345⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 7, 6, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 3, 1, 2, 7, 6, 9, 8, 4, 5, 10, 11]⟩, 345⟩, #v[0, 2, 3, 1, 8, 9, 5, 4, 7, 6, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[345]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 345) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 345) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 345) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 345) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 153) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 57) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 57) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 345 := by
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

end Chunk0369

namespace Chunk0370

def targetRow : Rows := [2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 448]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 346⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 346⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 346⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 2, 1, 3, 4, 5, 9, 8, 6, 7, 10, 11]⟩, 346⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 7, 6, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 346⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 346⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 346⟩, #v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 2, 3, 1, 9, 8, 4, 5, 6, 7, 10, 11]⟩, 346⟩, #v[0, 3, 1, 2, 6, 7, 8, 9, 5, 4, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 346⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 3, 1, 2, 6, 7, 9, 8, 4, 5, 10, 11]⟩, 346⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 7, 6, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[0, 3, 2, 1, 8, 9, 6, 7, 4, 5, 10, 11]⟩, 346⟩, #v[0, 3, 2, 1, 8, 9, 6, 7, 4, 5, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 3, 2, 1, 9, 8, 6, 7, 4, 5, 10, 11]⟩, 346⟩, #v[0, 3, 2, 1, 8, 9, 6, 7, 5, 4, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[346]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 346) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 346) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 346) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 346) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 154) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 58) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 58) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 346 := by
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

end Chunk0370

namespace Chunk0371

def targetRow : Rows := [2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 960]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 347⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 347⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 347⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[347]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 347) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 347) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 347) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 347) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 155) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 59) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 347 := by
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

end Chunk0371

namespace Chunk0372

def targetRow : Rows := [2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 348⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 348⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 348⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[348]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 348) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 348) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 348) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 348) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 156) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 60) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 60) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 348 := by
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

end Chunk0372

namespace Chunk0373

def targetRow : Rows := [2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1088]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 349⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 349⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 349⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 7, 6, 10, 11]⟩, 349⟩, #v[0, 2, 1, 3, 4, 5, 9, 8, 6, 7, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 349⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 1, 3, 2, 7, 6, 4, 5, 8, 9, 10, 11]⟩, 349⟩, #v[0, 1, 3, 2, 6, 7, 5, 4, 8, 9, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 349⟩, #v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 2, 3, 1, 8, 9, 4, 5, 7, 6, 10, 11]⟩, 349⟩, #v[0, 3, 1, 2, 6, 7, 9, 8, 4, 5, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 349⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 3, 1, 2, 7, 6, 8, 9, 4, 5, 10, 11]⟩, 349⟩, #v[0, 2, 3, 1, 8, 9, 5, 4, 6, 7, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 3, 2, 1, 8, 9, 6, 7, 4, 5, 10, 11]⟩, 349⟩, #v[0, 3, 2, 1, 8, 9, 6, 7, 4, 5, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 3, 2, 1, 8, 9, 7, 6, 4, 5, 10, 11]⟩, 349⟩, #v[0, 3, 2, 1, 8, 9, 7, 6, 4, 5, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[349]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 349) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 349) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 349) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 349) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 157) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 61) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 61) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 349 := by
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

end Chunk0373

namespace Chunk0374

def targetRow : Rows := [2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1216]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 350⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 350⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 350⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 350⟩, #v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 350⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 3, 2, 1, 8, 9, 6, 7, 4, 5, 10, 11]⟩, 350⟩, #v[0, 3, 2, 1, 8, 9, 6, 7, 4, 5, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[350]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 350) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 350) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 350) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 350) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 158) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 62) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 62) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 350 := by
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

end Chunk0374

namespace Chunk0375

def targetRow : Rows := [2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1344]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 351⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 351⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 351⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 351⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 351⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 1, 3, 2, 7, 6, 4, 5, 8, 9, 10, 11]⟩, 351⟩, #v[0, 1, 3, 2, 6, 7, 5, 4, 8, 9, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 351⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 3, 2, 7, 6, 4, 5, 9, 8, 10, 11]⟩, 351⟩, #v[0, 1, 3, 2, 6, 7, 5, 4, 9, 8, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 351⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[0, 3, 1, 2, 7, 6, 8, 9, 4, 5, 10, 11]⟩, 351⟩, #v[0, 2, 3, 1, 8, 9, 5, 4, 6, 7, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[0, 3, 1, 2, 6, 7, 9, 8, 4, 5, 10, 11]⟩, 351⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 7, 6, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 3, 1, 2, 7, 6, 9, 8, 4, 5, 10, 11]⟩, 351⟩, #v[0, 2, 3, 1, 8, 9, 5, 4, 7, 6, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[351]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 351) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 351) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 351) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 351) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 159) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 63) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 63) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 351 := by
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

end Chunk0375

namespace Chunk0376

def targetRow : Rows := [2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1472]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 352⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 352⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 352⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[2032, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 2, 1, 3, 4, 5, 9, 8, 6, 7, 10, 11]⟩, 352⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 7, 6, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 352⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 352⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 352⟩, #v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[2032, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 2, 3, 1, 9, 8, 4, 5, 6, 7, 10, 11]⟩, 352⟩, #v[0, 3, 1, 2, 6, 7, 8, 9, 5, 4, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 352⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[0, 3, 1, 2, 6, 7, 9, 8, 4, 5, 10, 11]⟩, 352⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 7, 6, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[0, 3, 2, 1, 8, 9, 6, 7, 4, 5, 10, 11]⟩, 352⟩, #v[0, 3, 2, 1, 8, 9, 6, 7, 4, 5, 10, 11]), (⟨[2032, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 3, 2, 1, 9, 8, 6, 7, 4, 5, 10, 11]⟩, 352⟩, #v[0, 3, 2, 1, 8, 9, 6, 7, 5, 4, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[352]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 352) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 352) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 352) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 352) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 160) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexRight modelSplit09_11Length (i := 64) (by decide)]
  unfold modelSplit11_13
  rw [modelIndexLeft modelLeaf11Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 352 := by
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

end Chunk0376

namespace Chunk0377

def targetRow : Rows := [2032, 1264, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1264, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 353⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1264, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 353⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 3312, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 353⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[2032, 3312, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 2, 1, 3, 4, 5, 9, 8, 6, 7, 10, 11]⟩, 353⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 7, 6, 10, 11]), (⟨[2032, 3312, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 353⟩, #v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[2032, 3312, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 2, 3, 1, 9, 8, 4, 5, 6, 7, 10, 11]⟩, 353⟩, #v[0, 3, 1, 2, 6, 7, 8, 9, 5, 4, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[353]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 353) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 353) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 353) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 353) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 161) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexRight modelSplit09_11Length (i := 65) (by decide)]
  unfold modelSplit11_13
  rw [modelIndexLeft modelLeaf11Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 353 := by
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

end Chunk0377

namespace Chunk0378

def targetRow : Rows := [2032, 1264, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1264, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 354⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 3312, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 354⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[2032, 3312, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 354⟩, #v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[354]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 354) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 354) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 354) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 354) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 162) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexRight modelSplit09_11Length (i := 66) (by decide)]
  unfold modelSplit11_13
  rw [modelIndexLeft modelLeaf11Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 354 := by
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

end Chunk0378

namespace Chunk0379

def targetRow : Rows := [2032, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 355⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 355⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 355⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[355]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 355) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 355) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 355) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 355) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 163) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexRight modelSplit09_11Length (i := 67) (by decide)]
  unfold modelSplit11_13
  rw [modelIndexLeft modelLeaf11Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 355 := by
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

end Chunk0379

namespace Chunk0380

def targetRow : Rows := [2032, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 356⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 356⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[356]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 356) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 356) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 356) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 356) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 164) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexRight modelSplit09_11Length (i := 68) (by decide)]
  unfold modelSplit11_13
  rw [modelIndexLeft modelLeaf11Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 356 := by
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

end Chunk0380

namespace Chunk0381

def targetRow : Rows := [2032, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 357⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[357]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 357) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 357) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 357) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 357) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 165) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexRight modelSplit09_11Length (i := 69) (by decide)]
  unfold modelSplit11_13
  rw [modelIndexLeft modelLeaf11Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 357 := by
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

end Chunk0381

namespace Chunk0382

def targetRow : Rows := [2032, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 358⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[358]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 358) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 358) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 358) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 358) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 166) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexRight modelSplit09_11Length (i := 70) (by decide)]
  unfold modelSplit11_13
  rw [modelIndexLeft modelLeaf11Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 358 := by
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

end Chunk0382

namespace Chunk0383

def targetRow : Rows := [2032, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 1522]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 1522], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 359⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 3568, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 1520], ⟨#v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]⟩, 359⟩, #v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[359]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 359) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 359) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 359) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 359) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 167) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexRight modelSplit09_11Length (i := 71) (by decide)]
  unfold modelSplit11_13
  rw [modelIndexLeft modelLeaf11Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 359 := by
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

end Chunk0383

#print axioms Chunk0360.target_located
#print axioms Chunk0360.route_verified
#print axioms Chunk0361.target_located
#print axioms Chunk0361.route_verified
#print axioms Chunk0362.target_located
#print axioms Chunk0362.route_verified
#print axioms Chunk0363.target_located
#print axioms Chunk0363.route_verified
#print axioms Chunk0364.target_located
#print axioms Chunk0364.route_verified
#print axioms Chunk0365.target_located
#print axioms Chunk0365.route_verified
#print axioms Chunk0366.target_located
#print axioms Chunk0366.route_verified
#print axioms Chunk0367.target_located
#print axioms Chunk0367.route_verified
#print axioms Chunk0368.target_located
#print axioms Chunk0368.route_verified
#print axioms Chunk0369.target_located
#print axioms Chunk0369.route_verified
#print axioms Chunk0370.target_located
#print axioms Chunk0370.route_verified
#print axioms Chunk0371.target_located
#print axioms Chunk0371.route_verified
#print axioms Chunk0372.target_located
#print axioms Chunk0372.route_verified
#print axioms Chunk0373.target_located
#print axioms Chunk0373.route_verified
#print axioms Chunk0374.target_located
#print axioms Chunk0374.route_verified
#print axioms Chunk0375.target_located
#print axioms Chunk0375.route_verified
#print axioms Chunk0376.target_located
#print axioms Chunk0376.route_verified
#print axioms Chunk0377.target_located
#print axioms Chunk0377.route_verified
#print axioms Chunk0378.target_located
#print axioms Chunk0378.route_verified
#print axioms Chunk0379.target_located
#print axioms Chunk0379.route_verified
#print axioms Chunk0380.target_located
#print axioms Chunk0380.route_verified
#print axioms Chunk0381.target_located
#print axioms Chunk0381.route_verified
#print axioms Chunk0382.target_located
#print axioms Chunk0382.route_verified
#print axioms Chunk0383.target_located
#print axioms Chunk0383.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
