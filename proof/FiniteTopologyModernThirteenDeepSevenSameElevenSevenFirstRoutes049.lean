module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk1176

def targetRow : Rows := [2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 384]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1107⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1107⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1107⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1107⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1107⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1107⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1107]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1107) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1107) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 275) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 275) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexLeft modelSplit32_35Length (i := 83) (by decide)]
  unfold modelSplit32_35
  rw [modelIndexRight modelLeaf32Length (i := 83) (by decide)]
  unfold modelSplit33_35
  rw [modelIndexRight modelLeaf33Length (i := 51) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1107 := by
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

end Chunk1176

namespace Chunk1177

def targetRow : Rows := [2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 448]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1108⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1108⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1108⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1108⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1108⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1108⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1108]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1108) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1108) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 276) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 276) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexLeft modelSplit32_35Length (i := 84) (by decide)]
  unfold modelSplit32_35
  rw [modelIndexRight modelLeaf32Length (i := 84) (by decide)]
  unfold modelSplit33_35
  rw [modelIndexRight modelLeaf33Length (i := 52) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1108 := by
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

end Chunk1177

namespace Chunk1178

def targetRow : Rows := [2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 896]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1109⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1109⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1109⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1109⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1109]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1109) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1109) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 277) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 277) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexLeft modelSplit32_35Length (i := 85) (by decide)]
  unfold modelSplit32_35
  rw [modelIndexRight modelLeaf32Length (i := 85) (by decide)]
  unfold modelSplit33_35
  rw [modelIndexRight modelLeaf33Length (i := 53) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1109 := by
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

end Chunk1178

namespace Chunk1179

def targetRow : Rows := [2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 960]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1110⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1110⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1110⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1110⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1110]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1110) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1110) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 278) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 278) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexLeft modelSplit32_35Length (i := 86) (by decide)]
  unfold modelSplit32_35
  rw [modelIndexRight modelLeaf32Length (i := 86) (by decide)]
  unfold modelSplit33_35
  rw [modelIndexRight modelLeaf33Length (i := 54) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1110 := by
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

end Chunk1179

namespace Chunk1180

def targetRow : Rows := [2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 1920]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1111⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1111]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1111) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1111) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 279) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 279) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexLeft modelSplit32_35Length (i := 87) (by decide)]
  unfold modelSplit32_35
  rw [modelIndexRight modelLeaf32Length (i := 87) (by decide)]
  unfold modelSplit33_35
  rw [modelIndexRight modelLeaf33Length (i := 55) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1111 := by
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

end Chunk1180

namespace Chunk1181

def targetRow : Rows := [2032, 2032, 4032, 3584, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4032, 3584, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1112⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4032, 3584, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1112⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1112]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1112) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1112) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 280) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 280) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexLeft modelSplit32_35Length (i := 88) (by decide)]
  unfold modelSplit32_35
  rw [modelIndexRight modelLeaf32Length (i := 88) (by decide)]
  unfold modelSplit33_35
  rw [modelIndexRight modelLeaf33Length (i := 56) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1112 := by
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

end Chunk1181

namespace Chunk1182

def targetRow : Rows := [2032, 2032, 4032, 3840, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4032, 3840, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1113⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4032, 3840, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1113⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4032, 3840, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1113⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1113]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1113) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1113) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 281) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 281) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexLeft modelSplit32_35Length (i := 89) (by decide)]
  unfold modelSplit32_35
  rw [modelIndexRight modelLeaf32Length (i := 89) (by decide)]
  unfold modelSplit33_35
  rw [modelIndexRight modelLeaf33Length (i := 57) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1113 := by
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

end Chunk1182

namespace Chunk1183

def targetRow : Rows := [2032, 2032, 4032, 3968, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4032, 3968, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1114⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4032, 3968, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1114⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 2032, 4032, 3968, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1114⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 2032, 4032, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1114⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1114]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1114) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1114) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 282) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 282) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexLeft modelSplit32_35Length (i := 90) (by decide)]
  unfold modelSplit32_35
  rw [modelIndexRight modelLeaf32Length (i := 90) (by decide)]
  unfold modelSplit33_35
  rw [modelIndexRight modelLeaf33Length (i := 58) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1114 := by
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

end Chunk1183

namespace Chunk1184

def targetRow : Rows := [2032, 2032, 4032, 4032, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4032, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1115⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4032, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1115⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 4032, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1115⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 4032, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 1115⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[2032, 2032, 4032, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 1115⟩, #v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1115]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1115) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1115) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 283) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 283) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexLeft modelSplit32_35Length (i := 91) (by decide)]
  unfold modelSplit32_35
  rw [modelIndexRight modelLeaf32Length (i := 91) (by decide)]
  unfold modelSplit33_35
  rw [modelIndexRight modelLeaf33Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1115 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl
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

end Chunk1184

namespace Chunk1185

def targetRow : Rows := [2032, 2032, 4048, 4064, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4048, 4064, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1116⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4048, 4064, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1116⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 4048, 4064, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1116⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 4048, 4064, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 1116⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[2032, 2032, 4048, 4064, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 1116⟩, #v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1116]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1116) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1116) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 284) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 284) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexLeft modelSplit32_35Length (i := 92) (by decide)]
  unfold modelSplit32_35
  rw [modelIndexRight modelLeaf32Length (i := 92) (by decide)]
  unfold modelSplit33_35
  rw [modelIndexRight modelLeaf33Length (i := 60) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1116 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl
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

end Chunk1185

namespace Chunk1186

def targetRow : Rows := [2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1117⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1117]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1117) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1117) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 285) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 285) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexLeft modelSplit32_35Length (i := 93) (by decide)]
  unfold modelSplit32_35
  rw [modelIndexRight modelLeaf32Length (i := 93) (by decide)]
  unfold modelSplit33_35
  rw [modelIndexRight modelLeaf33Length (i := 61) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1117 := by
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

end Chunk1186

namespace Chunk1187

def targetRow : Rows := [2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1118⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1118⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1118⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 1118⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1118]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1118) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1118) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 286) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 286) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexLeft modelSplit32_35Length (i := 94) (by decide)]
  unfold modelSplit32_35
  rw [modelIndexRight modelLeaf32Length (i := 94) (by decide)]
  unfold modelSplit33_35
  rw [modelIndexRight modelLeaf33Length (i := 62) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1118 := by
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

end Chunk1187

namespace Chunk1188

def targetRow : Rows := [2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 96]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1119⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1119⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1119⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1119⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 1119⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1119⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1119]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1119) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1119) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 287) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 287) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexLeft modelSplit32_35Length (i := 95) (by decide)]
  unfold modelSplit32_35
  rw [modelIndexRight modelLeaf32Length (i := 95) (by decide)]
  unfold modelSplit33_35
  rw [modelIndexRight modelLeaf33Length (i := 63) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1119 := by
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

end Chunk1188

namespace Chunk1189

def targetRow : Rows := [2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 224]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1120⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1120⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1120⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 1120⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1120]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1120) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1120) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 288) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 288) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 96) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 0) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1120 := by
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

end Chunk1189

namespace Chunk1190

def targetRow : Rows := [2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 480]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1121⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1121]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1121) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1121) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 289) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 289) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 97) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 1) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1121 := by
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

end Chunk1190

namespace Chunk1191

def targetRow : Rows := [2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1122⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1122⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1122]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1122) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1122) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 290) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 290) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 98) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 2) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1122 := by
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

end Chunk1191

namespace Chunk1192

def targetRow : Rows := [2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 544]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1123⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1123⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1123⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 1123⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1123⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 1123⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 10, 9, 11]⟩, 1123⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 10, 9, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 10, 9, 11]⟩, 1123⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1123]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1123) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1123) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 291) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 291) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 99) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 3) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1123 := by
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

end Chunk1192

namespace Chunk1193

def targetRow : Rows := [2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 608]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1124⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1124⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1124⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1124⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 1124⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1124⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1124⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 1124⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 10, 9, 11]⟩, 1124⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 10, 9, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 10, 9, 11]⟩, 1124⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 10, 9, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 10, 9, 11]⟩, 1124⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 10, 9, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 10, 9, 11]⟩, 1124⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1124]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1124) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1124) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 292) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 292) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 100) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 4) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1124 := by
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

end Chunk1193

namespace Chunk1194

def targetRow : Rows := [2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 736]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1125⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1125⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1125⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 1125⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1125⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11]⟩, 1125⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 10, 9, 11]⟩, 1125⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 10, 9, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 10, 9, 11]⟩, 1125⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1125]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1125) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1125) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 293) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 293) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 101) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 5) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1125 := by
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

end Chunk1194

namespace Chunk1195

def targetRow : Rows := [2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 992]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1126⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1126⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1126]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1126) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1126) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 294) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 294) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 102) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 6) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1126 := by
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

end Chunk1195

namespace Chunk1196

def targetRow : Rows := [2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1536]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1127⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1127]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1127) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1127) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 295) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 295) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 103) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 7) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1127 := by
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

end Chunk1196

namespace Chunk1197

def targetRow : Rows := [2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1568]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1128⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1128⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1128⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 1128⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1128]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1128) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1128) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 296) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 296) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 104) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 8) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1128 := by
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

end Chunk1197

namespace Chunk1198

def targetRow : Rows := [2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1632]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1129⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1129⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1129⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1129⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 1129⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1129⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1129]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1129) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1129) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 297) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 297) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 105) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 9) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1129 := by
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

end Chunk1198

namespace Chunk1199

def targetRow : Rows := [2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1760]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1130⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1130⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1130⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2032, 2032, 4064, 1536, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 1130⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1130]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1130) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1130) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 298) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 298) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 106) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 10) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1130 := by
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

end Chunk1199

#print axioms Chunk1176.target_located
#print axioms Chunk1176.route_verified
#print axioms Chunk1177.target_located
#print axioms Chunk1177.route_verified
#print axioms Chunk1178.target_located
#print axioms Chunk1178.route_verified
#print axioms Chunk1179.target_located
#print axioms Chunk1179.route_verified
#print axioms Chunk1180.target_located
#print axioms Chunk1180.route_verified
#print axioms Chunk1181.target_located
#print axioms Chunk1181.route_verified
#print axioms Chunk1182.target_located
#print axioms Chunk1182.route_verified
#print axioms Chunk1183.target_located
#print axioms Chunk1183.route_verified
#print axioms Chunk1184.target_located
#print axioms Chunk1184.route_verified
#print axioms Chunk1185.target_located
#print axioms Chunk1185.route_verified
#print axioms Chunk1186.target_located
#print axioms Chunk1186.route_verified
#print axioms Chunk1187.target_located
#print axioms Chunk1187.route_verified
#print axioms Chunk1188.target_located
#print axioms Chunk1188.route_verified
#print axioms Chunk1189.target_located
#print axioms Chunk1189.route_verified
#print axioms Chunk1190.target_located
#print axioms Chunk1190.route_verified
#print axioms Chunk1191.target_located
#print axioms Chunk1191.route_verified
#print axioms Chunk1192.target_located
#print axioms Chunk1192.route_verified
#print axioms Chunk1193.target_located
#print axioms Chunk1193.route_verified
#print axioms Chunk1194.target_located
#print axioms Chunk1194.route_verified
#print axioms Chunk1195.target_located
#print axioms Chunk1195.route_verified
#print axioms Chunk1196.target_located
#print axioms Chunk1196.route_verified
#print axioms Chunk1197.target_located
#print axioms Chunk1197.route_verified
#print axioms Chunk1198.target_located
#print axioms Chunk1198.route_verified
#print axioms Chunk1199.target_located
#print axioms Chunk1199.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
