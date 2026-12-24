module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0936

def targetRow : Rows := [2032, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 2024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 2024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 896⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 2016], ⟨#v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 10, 3]⟩, 896⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 10, 3])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[896]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 896) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 896) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 64) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 64) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 64) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 64) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 32) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 896 := by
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

end Chunk0936

namespace Chunk0937

def targetRow : Rows := [2032, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 2033]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 2033], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 897⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 2034], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 897⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 2036], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 897⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 2032], ⟨#v[1, 2, 11, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 897⟩, #v[11, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 2]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 2032], ⟨#v[1, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 897⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 2032], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 897⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[897]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 897) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 897) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 65) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 65) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 65) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 65) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 33) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 897 := by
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

end Chunk0937

namespace Chunk0938

def targetRow : Rows := [2032, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 898⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 898⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 898⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 898⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 898⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 898⟩, #v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[2032, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 4, 11]⟩, 898⟩, #v[0, 1, 2, 3, 10, 4, 5, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[898]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 898) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 898) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 66) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 66) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 66) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 66) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 34) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 898 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0938

namespace Chunk0939

def targetRow : Rows := [2032, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 2033]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 2033], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 899⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 2034], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 899⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 2036], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 899⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 2040], ⟨#v[1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 899⟩, #v[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 2032], ⟨#v[1, 2, 3, 11, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 899⟩, #v[11, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 3]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 2032], ⟨#v[1, 2, 11, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 899⟩, #v[11, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 2]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 2032], ⟨#v[1, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 899⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 2032], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 899⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[899]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 899) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 899) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 67) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 67) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 67) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 67) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 35) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 899 := by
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

end Chunk0939

namespace Chunk0940

def targetRow : Rows := [2032, 2032, 2032, 3584, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 3584, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 900⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[900]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 900) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 900) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 68) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 68) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 68) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 68) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 36) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 900 := by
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

end Chunk0940

namespace Chunk0941

def targetRow : Rows := [2032, 2032, 2032, 3584, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 3584, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 901⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 3584, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 901⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[901]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 901) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 901) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 69) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 69) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 69) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 69) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 37) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 901 := by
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

end Chunk0941

namespace Chunk0942

def targetRow : Rows := [2032, 2032, 2032, 3840, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 3840, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 902⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[902]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 902) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 902) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 70) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 70) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 70) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 70) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 38) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 902 := by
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

end Chunk0942

namespace Chunk0943

def targetRow : Rows := [2032, 2032, 2032, 3840, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 3840, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 903⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 3840, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 903⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 2032, 3840, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 903⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[903]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 903) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 903) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 71) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 71) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 71) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 71) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 39) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 903 := by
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

end Chunk0943

namespace Chunk0944

def targetRow : Rows := [2032, 2032, 2032, 3840, 0, 0, 0, 0, 0, 0, 0, 768]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 3840, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 904⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 3840, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 904⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 2032, 3840, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 904⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[904]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 904) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 904) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 72) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 72) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 72) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 72) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 40) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 904 := by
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

end Chunk0944

namespace Chunk0945

def targetRow : Rows := [2032, 2032, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 905⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[905]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 905) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 905) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 73) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 73) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 73) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 73) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 41) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 905 := by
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

end Chunk0945

namespace Chunk0946

def targetRow : Rows := [2032, 2032, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 906⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 906⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 2032, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 906⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 2032, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 906⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[906]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 906) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 906) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 74) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 74) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 74) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 74) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 42) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 906 := by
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

end Chunk0946

namespace Chunk0947

def targetRow : Rows := [2032, 2032, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 384]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 907⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 907⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 907⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 2032, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 907⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 907⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 2032, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 907⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[907]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 907) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 907) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 75) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 75) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 75) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 75) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 43) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 907 := by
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

end Chunk0947

namespace Chunk0948

def targetRow : Rows := [2032, 2032, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 896]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 908⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 908⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 908⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 2032, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 908⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[908]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 908) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 908) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 76) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 76) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 76) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 76) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 44) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 908 := by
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

end Chunk0948

namespace Chunk0949

def targetRow : Rows := [2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 909⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[909]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 909) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 909) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 77) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 77) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 77) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 77) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 45) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 909 := by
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

end Chunk0949

namespace Chunk0950

def targetRow : Rows := [2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 910⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 910⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 910⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 910⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 910⟩, #v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[910]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 910) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 910) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 78) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 78) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 78) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 78) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 46) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 910 := by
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

end Chunk0950

namespace Chunk0951

def targetRow : Rows := [2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 192]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 911⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 911⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 911⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 911⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 911⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 911⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 911⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7, 11]⟩, 911⟩, #v[0, 1, 2, 3, 4, 5, 7, 10, 6, 8, 9, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7, 11]⟩, 911⟩, #v[0, 1, 2, 3, 4, 5, 8, 10, 6, 7, 9, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11]⟩, 911⟩, #v[0, 1, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[911]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 911) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 911) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 79) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 79) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 79) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 79) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 47) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 911 := by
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

end Chunk0951

namespace Chunk0952

def targetRow : Rows := [2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 448]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 912⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 912⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 912⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 912⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 912⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 912⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 10, 8, 11]⟩, 912⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 10, 6, 9, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 912⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 10, 7, 8, 11]⟩, 912⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 10, 6, 8, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11]⟩, 912⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[912]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 912) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 912) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 80) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 80) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 80) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 80) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 48) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 912 := by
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

end Chunk0952

namespace Chunk0953

def targetRow : Rows := [2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 960]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 913⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 913⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 913⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 913⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[2032, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩, 913⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[913]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 913) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 913) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 81) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 81) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 81) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 81) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 49) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 913 := by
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

end Chunk0953

namespace Chunk0954

def targetRow : Rows := [2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 914⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[914]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 914) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 914) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 82) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 82) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 82) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 82) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 50) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 914 := by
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

end Chunk0954

namespace Chunk0955

def targetRow : Rows := [2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 915⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 915⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 915⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 915⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 915⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5, 11]⟩, 915⟩, #v[0, 1, 2, 3, 4, 10, 5, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[915]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 915) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 915) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 83) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 83) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 83) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 83) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 51) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 915 := by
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

end Chunk0955

namespace Chunk0956

def targetRow : Rows := [2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 96]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 916⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 916⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 916⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 916⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 916⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 916⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 916⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10, 11]⟩, 916⟩, #v[0, 1, 2, 3, 4, 6, 9, 5, 7, 8, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10, 11]⟩, 916⟩, #v[0, 1, 2, 3, 4, 7, 9, 5, 6, 8, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]⟩, 916⟩, #v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 916⟩, #v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6, 11]⟩, 916⟩, #v[0, 1, 2, 3, 4, 6, 10, 5, 7, 8, 9, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6, 11]⟩, 916⟩, #v[0, 1, 2, 3, 4, 7, 10, 5, 6, 8, 9, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6, 11]⟩, 916⟩, #v[0, 1, 2, 3, 4, 8, 10, 5, 6, 7, 9, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6, 11]⟩, 916⟩, #v[0, 1, 2, 3, 4, 9, 10, 5, 6, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[916]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 916) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 916) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 84) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 84) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 84) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 84) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 52) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 916 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0956

namespace Chunk0957

def targetRow : Rows := [2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 224]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 917⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 917⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 917⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 917⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 917⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 917⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10, 11]⟩, 917⟩, #v[0, 1, 2, 3, 4, 6, 7, 9, 5, 8, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 917⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10, 11]⟩, 917⟩, #v[0, 1, 2, 3, 4, 6, 8, 9, 5, 7, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]⟩, 917⟩, #v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 917⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7, 11]⟩, 917⟩, #v[0, 1, 2, 3, 4, 5, 7, 10, 6, 8, 9, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7, 11]⟩, 917⟩, #v[0, 1, 2, 3, 4, 6, 7, 10, 5, 8, 9, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7, 11]⟩, 917⟩, #v[0, 1, 2, 3, 4, 5, 8, 10, 6, 7, 9, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7, 11]⟩, 917⟩, #v[0, 1, 2, 3, 4, 6, 8, 10, 5, 7, 9, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7, 11]⟩, 917⟩, #v[0, 1, 2, 3, 4, 7, 8, 10, 5, 6, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[917]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 917) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 917) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 85) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 85) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 85) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 85) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 53) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 917 := by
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

end Chunk0957

namespace Chunk0958

def targetRow : Rows := [2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 224]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11]⟩, 917⟩, #v[0, 1, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7, 11]⟩, 917⟩, #v[0, 1, 2, 3, 4, 6, 9, 10, 5, 7, 8, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7, 11]⟩, 917⟩, #v[0, 1, 2, 3, 4, 7, 9, 10, 5, 6, 8, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7, 11]⟩, 917⟩, #v[0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[917]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 917) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 917) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 85) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 85) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 85) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 85) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 53) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 917 := by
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

end Chunk0958

namespace Chunk0959

def targetRow : Rows := [2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 480]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 918⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 918⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 918⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 918⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]⟩, 918⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 918⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 918⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 10, 8, 11]⟩, 918⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 10, 6, 9, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 2, 3, 4, 9, 5, 6, 7, 10, 8, 11]⟩, 918⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 10, 5, 9, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 918⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 10, 7, 8, 11]⟩, 918⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 10, 6, 8, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 1, 2, 3, 4, 9, 5, 6, 10, 7, 8, 11]⟩, 918⟩, #v[0, 1, 2, 3, 4, 6, 7, 9, 10, 5, 8, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 1, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11]⟩, 918⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 1, 2, 3, 4, 9, 5, 10, 6, 7, 8, 11]⟩, 918⟩, #v[0, 1, 2, 3, 4, 6, 8, 9, 10, 5, 7, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 3, 4, 9, 10, 5, 6, 7, 8, 11]⟩, 918⟩, #v[0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[918]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 918) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 918) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 86) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 86) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 86) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 86) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 54) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 918 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk0959

#print axioms Chunk0936.target_located
#print axioms Chunk0936.route_verified
#print axioms Chunk0937.target_located
#print axioms Chunk0937.route_verified
#print axioms Chunk0938.target_located
#print axioms Chunk0938.route_verified
#print axioms Chunk0939.target_located
#print axioms Chunk0939.route_verified
#print axioms Chunk0940.target_located
#print axioms Chunk0940.route_verified
#print axioms Chunk0941.target_located
#print axioms Chunk0941.route_verified
#print axioms Chunk0942.target_located
#print axioms Chunk0942.route_verified
#print axioms Chunk0943.target_located
#print axioms Chunk0943.route_verified
#print axioms Chunk0944.target_located
#print axioms Chunk0944.route_verified
#print axioms Chunk0945.target_located
#print axioms Chunk0945.route_verified
#print axioms Chunk0946.target_located
#print axioms Chunk0946.route_verified
#print axioms Chunk0947.target_located
#print axioms Chunk0947.route_verified
#print axioms Chunk0948.target_located
#print axioms Chunk0948.route_verified
#print axioms Chunk0949.target_located
#print axioms Chunk0949.route_verified
#print axioms Chunk0950.target_located
#print axioms Chunk0950.route_verified
#print axioms Chunk0951.target_located
#print axioms Chunk0951.route_verified
#print axioms Chunk0952.target_located
#print axioms Chunk0952.route_verified
#print axioms Chunk0953.target_located
#print axioms Chunk0953.route_verified
#print axioms Chunk0954.target_located
#print axioms Chunk0954.route_verified
#print axioms Chunk0955.target_located
#print axioms Chunk0955.route_verified
#print axioms Chunk0956.target_located
#print axioms Chunk0956.route_verified
#print axioms Chunk0957.target_located
#print axioms Chunk0957.route_verified
#print axioms Chunk0958.target_located
#print axioms Chunk0958.route_verified
#print axioms Chunk0959.target_located
#print axioms Chunk0959.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
