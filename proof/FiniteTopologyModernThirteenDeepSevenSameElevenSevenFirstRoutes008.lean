module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0192

def targetRow : Rows := [1520, 3824, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 182⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 182⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 182⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 182⟩, #v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[182]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 182) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 182) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 182) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 182) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 182) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 86) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 54) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 182 := by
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

end Chunk0192

namespace Chunk0193

def targetRow : Rows := [1520, 3824, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 183⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 183⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3568, 1776, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 183⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 183⟩, #v[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[183]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 183) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 183) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 183) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 183) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 183) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 87) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 55) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 183 := by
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

end Chunk0193

namespace Chunk0194

def targetRow : Rows := [1520, 3824, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 184⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 3888, 4032, 0, 0, 0, 0, 0, 2048, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 10, 9]⟩, 184⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 10, 9]), (⟨[3568, 1776, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 184⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 3888, 4032, 0, 0, 0, 0, 2048, 0, 0, 0], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 11, 8, 10, 9]⟩, 184⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 11, 10, 8])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[184]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 184) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 184) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 184) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 184) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 184) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 88) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 56) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 184 := by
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

end Chunk0194

namespace Chunk0195

def targetRow : Rows := [1520, 3824, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 185⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3568, 1776, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 185⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[185]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 185) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 185) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 185) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 185) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 185) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 89) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 57) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 185 := by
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

end Chunk0195

namespace Chunk0196

def targetRow : Rows := [1520, 3824, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 186⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 186⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 186⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3568, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 186⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 186⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 186⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[3568, 3824, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 186⟩, #v[2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[3568, 3824, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 2, 0, 3, 5, 4, 6, 9, 7, 8, 10, 11]⟩, 186⟩, #v[2, 0, 1, 3, 5, 4, 6, 8, 9, 7, 10, 11]), (⟨[3568, 3824, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 2, 0, 3, 5, 6, 4, 9, 7, 8, 10, 11]⟩, 186⟩, #v[2, 0, 1, 3, 6, 4, 5, 8, 9, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[186]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 186) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 186) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 186) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 186) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 186) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 90) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 58) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 186 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0196

namespace Chunk0197

def targetRow : Rows := [1520, 3824, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 187⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3568, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 187⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3568, 3824, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 187⟩, #v[2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[187]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 187) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 187) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 187) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 187) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 187) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 91) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 187 := by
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

end Chunk0197

namespace Chunk0198

def targetRow : Rows := [1520, 3824, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 188⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3568, 1776, 3952, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 188⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3568, 3824, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 188⟩, #v[2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[188]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 188) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 188) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 188) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 188) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 188) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 92) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 60) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 188 := by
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

end Chunk0198

namespace Chunk0199

def targetRow : Rows := [1520, 3824, 3952, 3968, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 3952, 3968, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 189⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1520, 3824, 3952, 3968, 0, 0, 0, 0, 0, 2048, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 10, 9]⟩, 189⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 10, 9]), (⟨[3568, 1776, 3952, 3968, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 189⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3568, 1776, 3952, 3968, 0, 0, 0, 0, 2048, 0, 0, 0], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 11, 8, 10, 9]⟩, 189⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 11, 10, 8]), (⟨[3568, 3824, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 189⟩, #v[2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[3568, 3824, 1904, 3968, 0, 0, 0, 2048, 0, 0, 0, 0], ⟨#v[1, 2, 0, 3, 4, 5, 6, 11, 7, 8, 10, 9]⟩, 189⟩, #v[2, 0, 1, 3, 4, 5, 6, 8, 9, 11, 10, 7])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[189]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 189) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 189) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 189) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 189) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 189) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 93) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 61) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 189 := by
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

end Chunk0199

namespace Chunk0200

def targetRow : Rows := [1520, 3824, 3952, 3968, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1520, 3824, 3952, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 190⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3568, 1776, 3952, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 190⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3568, 3824, 1904, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 190⟩, #v[2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[190]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 190) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 190) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 190) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 190) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 190) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 94) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 62) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 190 := by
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

end Chunk0200

namespace Chunk0201

def targetRow : Rows := [1776, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 191⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 191⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[191]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 191) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 191) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 191) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 191) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexRight modelSplit00_03Length (i := 191) (by decide)]
  unfold modelSplit03_06
  rw [modelIndexRight modelLeaf03Length (i := 95) (by decide)]
  unfold modelSplit04_06
  rw [modelIndexRight modelLeaf04Length (i := 63) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 191 := by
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

end Chunk0201

namespace Chunk0202

def targetRow : Rows := [1776, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 192⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 192⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1776, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 192⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[192]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 192) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 192) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 192) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 192) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 0) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 192 := by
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

end Chunk0202

namespace Chunk0203

def targetRow : Rows := [1776, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 193⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 193⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[193]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 193) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 193) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 193) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 193) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 1) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 193 := by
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

end Chunk0203

namespace Chunk0204

def targetRow : Rows := [1776, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1777]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1777], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 194⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1906], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 194⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1776, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1972], ⟨#v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 194⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1776, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1968], ⟨#v[1, 2, 11, 3, 4, 5, 8, 6, 7, 9, 10, 0]⟩, 194⟩, #v[11, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 2]), (⟨[1776, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1904], ⟨#v[1, 11, 2, 3, 4, 5, 6, 8, 7, 9, 10, 0]⟩, 194⟩, #v[11, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 1]), (⟨[3824, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1776], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 194⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[194]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 194) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 194) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 194) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 194) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 2) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 194 := by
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

end Chunk0204

namespace Chunk0205

def targetRow : Rows := [1776, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1992]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1992], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 195⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 10, 3]⟩, 195⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 10, 3])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[195]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 195) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 195) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 195) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 195) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 3) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 195 := by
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

end Chunk0205

namespace Chunk0206

def targetRow : Rows := [1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 196⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[196]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 196) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 196) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 196) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 196) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 4) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 196 := by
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

end Chunk0206

namespace Chunk0207

def targetRow : Rows := [1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 197⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 197⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 197⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[197]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 197) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 197) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 197) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 197) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 5) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 197 := by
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

end Chunk0207

namespace Chunk0208

def targetRow : Rows := [1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 192]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 198⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 198⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 198⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[198]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 198) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 198) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 198) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 198) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 6) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 198 := by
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

end Chunk0208

namespace Chunk0209

def targetRow : Rows := [1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 448]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 199⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[199]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 199) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 199) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 199) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 199) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 7) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 199 := by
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

end Chunk0209

namespace Chunk0210

def targetRow : Rows := [1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 200⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 200⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[200]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 200) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 200) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 200) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 200) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 8) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 200 := by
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

end Chunk0210

namespace Chunk0211

def targetRow : Rows := [1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 576]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 201⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 201⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 201⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 201⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 201⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 10, 9, 11]⟩, 201⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[201]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 201) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 201) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 201) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 201) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 9) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 201 := by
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

end Chunk0211

namespace Chunk0212

def targetRow : Rows := [1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 704]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 202⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 202⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 202⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 202⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11]⟩, 202⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11]), (⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[1, 2, 0, 3, 4, 5, 8, 6, 7, 10, 9, 11]⟩, 202⟩, #v[2, 0, 1, 3, 4, 5, 7, 8, 6, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[202]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 202) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 202) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 202) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 202) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 10) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 202 := by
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

end Chunk0212

namespace Chunk0213

def targetRow : Rows := [1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 960]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 203⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 203⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[203]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 203) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 203) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 203) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 203) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 11) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 203 := by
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

end Chunk0213

namespace Chunk0214

def targetRow : Rows := [1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 1536]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 204⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[204]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 204) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 204) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 204) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 204) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 12) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 204 := by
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

end Chunk0214

namespace Chunk0215

def targetRow : Rows := [1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 1600]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 205⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 205⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1776, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 205⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[205]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 205) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 205) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 205) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 205) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 13) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexLeft modelLeaf06Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 205 := by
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

end Chunk0215

#print axioms Chunk0192.target_located
#print axioms Chunk0192.route_verified
#print axioms Chunk0193.target_located
#print axioms Chunk0193.route_verified
#print axioms Chunk0194.target_located
#print axioms Chunk0194.route_verified
#print axioms Chunk0195.target_located
#print axioms Chunk0195.route_verified
#print axioms Chunk0196.target_located
#print axioms Chunk0196.route_verified
#print axioms Chunk0197.target_located
#print axioms Chunk0197.route_verified
#print axioms Chunk0198.target_located
#print axioms Chunk0198.route_verified
#print axioms Chunk0199.target_located
#print axioms Chunk0199.route_verified
#print axioms Chunk0200.target_located
#print axioms Chunk0200.route_verified
#print axioms Chunk0201.target_located
#print axioms Chunk0201.route_verified
#print axioms Chunk0202.target_located
#print axioms Chunk0202.route_verified
#print axioms Chunk0203.target_located
#print axioms Chunk0203.route_verified
#print axioms Chunk0204.target_located
#print axioms Chunk0204.route_verified
#print axioms Chunk0205.target_located
#print axioms Chunk0205.route_verified
#print axioms Chunk0206.target_located
#print axioms Chunk0206.route_verified
#print axioms Chunk0207.target_located
#print axioms Chunk0207.route_verified
#print axioms Chunk0208.target_located
#print axioms Chunk0208.route_verified
#print axioms Chunk0209.target_located
#print axioms Chunk0209.route_verified
#print axioms Chunk0210.target_located
#print axioms Chunk0210.route_verified
#print axioms Chunk0211.target_located
#print axioms Chunk0211.route_verified
#print axioms Chunk0212.target_located
#print axioms Chunk0212.route_verified
#print axioms Chunk0213.target_located
#print axioms Chunk0213.route_verified
#print axioms Chunk0214.target_located
#print axioms Chunk0214.route_verified
#print axioms Chunk0215.target_located
#print axioms Chunk0215.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
