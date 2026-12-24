module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk1200

def targetRow : Rows := [2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1131⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1131]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1131) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1131) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 299) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 299) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 107) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 11) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1131 := by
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

end Chunk1200

namespace Chunk1201

def targetRow : Rows := [2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1132⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1132⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1132⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1132]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1132) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1132) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 300) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 300) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 108) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 12) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1132 := by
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

end Chunk1201

namespace Chunk1202

def targetRow : Rows := [2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 96]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1133⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1133⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1133⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1133]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1133) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1133) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 301) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 301) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 109) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 13) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1133 := by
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

end Chunk1202

namespace Chunk1203

def targetRow : Rows := [2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 224]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1134⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1134]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1134) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1134) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 302) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 302) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 110) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 14) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1134 := by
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

end Chunk1203

namespace Chunk1204

def targetRow : Rows := [2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1135⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1135⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1135⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1135]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1135) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1135) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 303) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 303) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 111) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 15) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1135 := by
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

end Chunk1204

namespace Chunk1205

def targetRow : Rows := [2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 288]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1136⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1136⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1136⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1136⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 1136⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 10, 11]⟩, 1136⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1136⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8, 11]⟩, 1136⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 9, 10, 8, 11]⟩, 1136⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1136]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1136) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1136) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 304) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 304) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 112) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 16) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1136 := by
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

end Chunk1205

namespace Chunk1206

def targetRow : Rows := [2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 352]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1137⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1137⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1137⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1137⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 1137⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 10, 11]⟩, 1137⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1137⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 9, 10, 8, 11]⟩, 1137⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 10, 8, 9, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 9, 10, 8, 11]⟩, 1137⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1137]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1137) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1137) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 305) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 305) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 113) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 17) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1137 := by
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

end Chunk1206

namespace Chunk1207

def targetRow : Rows := [2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 480]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1138⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1138⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1138⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1138]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1138) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1138) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 306) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 306) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 114) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 18) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1138 := by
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

end Chunk1207

namespace Chunk1208

def targetRow : Rows := [2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 768]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1139⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1139⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1139⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1139]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1139) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1139) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 307) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 307) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 115) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 19) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1139 := by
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

end Chunk1208

namespace Chunk1209

def targetRow : Rows := [2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 800]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1140⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1140⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1140⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1140⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 1140⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 10, 9, 11]⟩, 1140⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 10, 9, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1140⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 10, 8, 9, 11]⟩, 1140⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 10, 8, 9, 11]⟩, 1140⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1140]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1140) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1140) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 308) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 308) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 116) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 20) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1140 := by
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

end Chunk1209

namespace Chunk1210

def targetRow : Rows := [2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 864]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1141⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1141⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1141⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1141⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 1141⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 10, 9, 11]⟩, 1141⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 10, 9, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1141⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 10, 8, 9, 11]⟩, 1141⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 9, 10, 8, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 10, 8, 9, 11]⟩, 1141⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1141]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1141) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1141) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 309) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 309) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 117) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 21) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1141 := by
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

end Chunk1210

namespace Chunk1211

def targetRow : Rows := [2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 992]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1142⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1142⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1142⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1142]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1142) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1142) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 310) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 310) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 118) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 22) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1142 := by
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

end Chunk1211

namespace Chunk1212

def targetRow : Rows := [2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1792]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1143⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1143]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1143) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1143) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 311) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 311) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 119) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 23) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1143 := by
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

end Chunk1212

namespace Chunk1213

def targetRow : Rows := [2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1824]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1144⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1144⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1144⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1144]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1144) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1144) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 312) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 312) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 120) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 24) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1144 := by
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

end Chunk1213

namespace Chunk1214

def targetRow : Rows := [2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1888]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1145⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1145⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1792, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1145⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1145]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1145) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1145) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 313) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 313) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 121) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 25) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1145 := by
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

end Chunk1214

namespace Chunk1215

def targetRow : Rows := [2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1146⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1146]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1146) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1146) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 314) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 314) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 122) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 26) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1146 := by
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

end Chunk1215

namespace Chunk1216

def targetRow : Rows := [2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1147⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1147⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1147]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1147) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1147) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 315) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 315) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 123) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 27) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1147 := by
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

end Chunk1216

namespace Chunk1217

def targetRow : Rows := [2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 96]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1148⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1148]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1148) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1148) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 316) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 316) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 124) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 28) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1148 := by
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

end Chunk1217

namespace Chunk1218

def targetRow : Rows := [2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1149⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1149⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1149⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1149⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1149]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1149) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1149) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 317) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 317) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 125) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 29) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1149 := by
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

end Chunk1218

namespace Chunk1219

def targetRow : Rows := [2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 160]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1150⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1150⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1150⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11]⟩, 1150⟩, #v[0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1150⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 1, 2, 3, 4, 6, 5, 8, 9, 7, 10, 11]⟩, 1150⟩, #v[0, 1, 2, 3, 4, 6, 5, 9, 7, 8, 10, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1150⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 1, 2, 3, 4, 6, 5, 8, 9, 10, 7, 11]⟩, 1150⟩, #v[0, 1, 2, 3, 4, 6, 5, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1150]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1150) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1150) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 318) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 318) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 126) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 30) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1150 := by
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

end Chunk1219

namespace Chunk1220

def targetRow : Rows := [2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 224]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1151⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1151⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1151⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1151⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1151]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1151) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1151) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 319) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 319) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 127) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 31) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexLeft modelLeaf35Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1151 := by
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

end Chunk1220

namespace Chunk1221

def targetRow : Rows := [2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 384]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1152⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1152⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1152⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1152⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1152⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1152⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1152]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1152) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1152) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 320) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 320) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 128) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 32) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexRight modelLeaf35Length (i := 32) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1152 := by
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

end Chunk1221

namespace Chunk1222

def targetRow : Rows := [2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 416]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1153⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1153⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1153⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 1153⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1153⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 1, 2, 3, 4, 6, 5, 9, 7, 8, 10, 11]⟩, 1153⟩, #v[0, 1, 2, 3, 4, 6, 5, 8, 9, 7, 10, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1153⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8, 11]⟩, 1153⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1153⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 1, 2, 3, 4, 6, 5, 9, 7, 10, 8, 11]⟩, 1153⟩, #v[0, 1, 2, 3, 4, 6, 5, 8, 10, 7, 9, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1153⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 9, 10, 7, 8, 11]⟩, 1153⟩, #v[0, 1, 2, 3, 4, 6, 5, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1153]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1153) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1153) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 321) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 321) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 129) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 33) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexRight modelLeaf35Length (i := 33) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1153 := by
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

end Chunk1222

namespace Chunk1223

def targetRow : Rows := [2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 480]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1154⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1154⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1154⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1154⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1154⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 2032, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1154⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1154]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1154) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1154) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 322) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 322) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 130) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexLeft modelSplit35_37Length (i := 34) (by decide)]
  unfold modelSplit35_37
  rw [modelIndexRight modelLeaf35Length (i := 34) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1154 := by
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

end Chunk1223

#print axioms Chunk1200.target_located
#print axioms Chunk1200.route_verified
#print axioms Chunk1201.target_located
#print axioms Chunk1201.route_verified
#print axioms Chunk1202.target_located
#print axioms Chunk1202.route_verified
#print axioms Chunk1203.target_located
#print axioms Chunk1203.route_verified
#print axioms Chunk1204.target_located
#print axioms Chunk1204.route_verified
#print axioms Chunk1205.target_located
#print axioms Chunk1205.route_verified
#print axioms Chunk1206.target_located
#print axioms Chunk1206.route_verified
#print axioms Chunk1207.target_located
#print axioms Chunk1207.route_verified
#print axioms Chunk1208.target_located
#print axioms Chunk1208.route_verified
#print axioms Chunk1209.target_located
#print axioms Chunk1209.route_verified
#print axioms Chunk1210.target_located
#print axioms Chunk1210.route_verified
#print axioms Chunk1211.target_located
#print axioms Chunk1211.route_verified
#print axioms Chunk1212.target_located
#print axioms Chunk1212.route_verified
#print axioms Chunk1213.target_located
#print axioms Chunk1213.route_verified
#print axioms Chunk1214.target_located
#print axioms Chunk1214.route_verified
#print axioms Chunk1215.target_located
#print axioms Chunk1215.route_verified
#print axioms Chunk1216.target_located
#print axioms Chunk1216.route_verified
#print axioms Chunk1217.target_located
#print axioms Chunk1217.route_verified
#print axioms Chunk1218.target_located
#print axioms Chunk1218.route_verified
#print axioms Chunk1219.target_located
#print axioms Chunk1219.route_verified
#print axioms Chunk1220.target_located
#print axioms Chunk1220.route_verified
#print axioms Chunk1221.target_located
#print axioms Chunk1221.route_verified
#print axioms Chunk1222.target_located
#print axioms Chunk1222.route_verified
#print axioms Chunk1223.target_located
#print axioms Chunk1223.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
