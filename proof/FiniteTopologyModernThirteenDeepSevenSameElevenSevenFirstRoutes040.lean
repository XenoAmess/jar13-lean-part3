module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0960

def targetRow : Rows := [2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 992]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 919⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 919⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 919⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 919⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩, 919⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]), (⟨[2032, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[0, 1, 2, 3, 4, 10, 5, 6, 7, 8, 9, 11]⟩, 919⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[919]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 919) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 919) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 87) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 87) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 87) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 87) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 55) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 919 := by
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

end Chunk0960

namespace Chunk0961

def targetRow : Rows := [2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 920⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 920⟩, #v[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 920⟩, #v[0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 920⟩, #v[1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[920]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 920) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 920) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 88) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 88) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 88) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 88) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 56) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 920 := by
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

end Chunk0961

namespace Chunk0962

def targetRow : Rows := [2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 921⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 921⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 921⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 921⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 921⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 921⟩, #v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 4, 11]⟩, 921⟩, #v[0, 1, 2, 3, 10, 4, 5, 6, 7, 8, 9, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 921⟩, #v[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 921⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 3, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 921⟩, #v[0, 1, 3, 2, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 3, 2, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 921⟩, #v[0, 1, 3, 2, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 3, 2, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 921⟩, #v[0, 1, 3, 2, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 3, 2, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 921⟩, #v[0, 1, 3, 2, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 3, 2, 5, 6, 7, 8, 9, 10, 4, 11]⟩, 921⟩, #v[0, 1, 3, 2, 10, 4, 5, 6, 7, 8, 9, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 921⟩, #v[0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 3, 1, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 921⟩, #v[0, 2, 3, 1, 5, 4, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[921]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 921) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 921) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 89) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 89) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 89) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 89) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 57) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 921 := by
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

end Chunk0962

namespace Chunk0963

def targetRow : Rows := [2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 921⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 3, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 921⟩, #v[0, 2, 3, 1, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 3, 1, 2, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 921⟩, #v[0, 2, 3, 1, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 3, 1, 2, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 921⟩, #v[0, 2, 3, 1, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 3, 1, 2, 5, 6, 7, 8, 9, 10, 4, 11]⟩, 921⟩, #v[0, 2, 3, 1, 10, 4, 5, 6, 7, 8, 9, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 921⟩, #v[1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[3, 0, 1, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 921⟩, #v[1, 2, 3, 0, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[3, 0, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 921⟩, #v[1, 2, 3, 0, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 921⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[3, 0, 1, 2, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 921⟩, #v[1, 2, 3, 0, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[3, 0, 1, 2, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 921⟩, #v[1, 2, 3, 0, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[3, 0, 1, 2, 5, 6, 7, 8, 9, 10, 4, 11]⟩, 921⟩, #v[1, 2, 3, 0, 10, 4, 5, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[921]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 921) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 921) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 89) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 89) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 89) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 89) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 57) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 921 := by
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

end Chunk0963

namespace Chunk0964

def targetRow : Rows := [2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 922⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 922⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 922⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 922⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 922⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 922⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 922⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 922⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 922⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 922⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 922⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 9, 5, 10, 11]⟩, 922⟩, #v[0, 1, 2, 3, 5, 9, 4, 6, 7, 8, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 9, 5, 10, 11]⟩, 922⟩, #v[0, 1, 2, 3, 6, 9, 4, 5, 7, 8, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 9, 5, 10, 11]⟩, 922⟩, #v[0, 1, 2, 3, 7, 9, 4, 5, 6, 8, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 922⟩, #v[0, 1, 2, 3, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5, 11]⟩, 922⟩, #v[0, 1, 2, 3, 4, 10, 5, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[922]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 922) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 922) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 90) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 90) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 90) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 90) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 58) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 922 := by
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

end Chunk0964

namespace Chunk0965

def targetRow : Rows := [2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 9, 10, 5, 11]⟩, 922⟩, #v[0, 1, 2, 3, 5, 10, 4, 6, 7, 8, 9, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 9, 10, 5, 11]⟩, 922⟩, #v[0, 1, 2, 3, 6, 10, 4, 5, 7, 8, 9, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 9, 10, 5, 11]⟩, 922⟩, #v[0, 1, 2, 3, 7, 10, 4, 5, 6, 8, 9, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 6, 7, 8, 9, 4, 10, 5, 11]⟩, 922⟩, #v[0, 1, 2, 3, 8, 10, 4, 5, 6, 7, 9, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 6, 7, 8, 9, 10, 4, 5, 11]⟩, 922⟩, #v[0, 1, 2, 3, 9, 10, 4, 5, 6, 7, 8, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 922⟩, #v[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 1, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 922⟩, #v[0, 1, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 1, 3, 2, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 922⟩, #v[0, 1, 3, 2, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 1, 3, 2, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 922⟩, #v[0, 1, 3, 2, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 1, 3, 2, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 922⟩, #v[0, 1, 3, 2, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 922⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[0, 1, 3, 2, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 922⟩, #v[0, 1, 3, 2, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 1, 3, 2, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 922⟩, #v[0, 1, 3, 2, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 1, 3, 2, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 922⟩, #v[0, 1, 3, 2, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 3, 2, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 922⟩, #v[0, 1, 3, 2, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 1, 3, 2, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 922⟩, #v[0, 1, 3, 2, 4, 9, 5, 6, 7, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[922]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 922) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 922) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 90) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 90) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 90) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 90) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 58) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 922 := by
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

end Chunk0965

namespace Chunk0966

def targetRow : Rows := [2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 1, 3, 2, 6, 4, 7, 8, 9, 5, 10, 11]⟩, 922⟩, #v[0, 1, 3, 2, 5, 9, 4, 6, 7, 8, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 1, 3, 2, 6, 7, 4, 8, 9, 5, 10, 11]⟩, 922⟩, #v[0, 1, 3, 2, 6, 9, 4, 5, 7, 8, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 3, 2, 6, 7, 8, 4, 9, 5, 10, 11]⟩, 922⟩, #v[0, 1, 3, 2, 7, 9, 4, 5, 6, 8, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 3, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 922⟩, #v[0, 1, 3, 2, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 1, 3, 2, 4, 6, 7, 8, 9, 10, 5, 11]⟩, 922⟩, #v[0, 1, 3, 2, 4, 10, 5, 6, 7, 8, 9, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 1, 3, 2, 6, 4, 7, 8, 9, 10, 5, 11]⟩, 922⟩, #v[0, 1, 3, 2, 5, 10, 4, 6, 7, 8, 9, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 1, 3, 2, 6, 7, 4, 8, 9, 10, 5, 11]⟩, 922⟩, #v[0, 1, 3, 2, 6, 10, 4, 5, 7, 8, 9, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 3, 2, 6, 7, 8, 4, 9, 10, 5, 11]⟩, 922⟩, #v[0, 1, 3, 2, 7, 10, 4, 5, 6, 8, 9, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 3, 2, 6, 7, 8, 9, 4, 10, 5, 11]⟩, 922⟩, #v[0, 1, 3, 2, 8, 10, 4, 5, 6, 7, 9, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 3, 2, 6, 7, 8, 9, 10, 4, 5, 11]⟩, 922⟩, #v[0, 1, 3, 2, 9, 10, 4, 5, 6, 7, 8, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 922⟩, #v[0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 3, 1, 2, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 922⟩, #v[0, 2, 3, 1, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 3, 1, 2, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 922⟩, #v[0, 2, 3, 1, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 3, 1, 2, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 922⟩, #v[0, 2, 3, 1, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 3, 1, 2, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 922⟩, #v[0, 2, 3, 1, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 3, 1, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 922⟩, #v[0, 2, 3, 1, 6, 7, 4, 5, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[922]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 922) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 922) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 90) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 90) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 90) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 90) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 58) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 922 := by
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

end Chunk0966

namespace Chunk0967

def targetRow : Rows := [2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[0, 3, 1, 2, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 922⟩, #v[0, 2, 3, 1, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 3, 1, 2, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 922⟩, #v[0, 2, 3, 1, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 3, 1, 2, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 922⟩, #v[0, 2, 3, 1, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 3, 1, 2, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 922⟩, #v[0, 2, 3, 1, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 3, 1, 2, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 922⟩, #v[0, 2, 3, 1, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 3, 1, 2, 6, 4, 7, 8, 9, 5, 10, 11]⟩, 922⟩, #v[0, 2, 3, 1, 5, 9, 4, 6, 7, 8, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 3, 1, 2, 6, 7, 4, 8, 9, 5, 10, 11]⟩, 922⟩, #v[0, 2, 3, 1, 6, 9, 4, 5, 7, 8, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 3, 1, 2, 6, 7, 8, 4, 9, 5, 10, 11]⟩, 922⟩, #v[0, 2, 3, 1, 7, 9, 4, 5, 6, 8, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 922⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 3, 1, 2, 4, 6, 7, 8, 9, 10, 5, 11]⟩, 922⟩, #v[0, 2, 3, 1, 4, 10, 5, 6, 7, 8, 9, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 3, 1, 2, 6, 4, 7, 8, 9, 10, 5, 11]⟩, 922⟩, #v[0, 2, 3, 1, 5, 10, 4, 6, 7, 8, 9, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 3, 1, 2, 6, 7, 4, 8, 9, 10, 5, 11]⟩, 922⟩, #v[0, 2, 3, 1, 6, 10, 4, 5, 7, 8, 9, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 3, 1, 2, 6, 7, 8, 4, 9, 10, 5, 11]⟩, 922⟩, #v[0, 2, 3, 1, 7, 10, 4, 5, 6, 8, 9, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 10, 5, 11]⟩, 922⟩, #v[0, 2, 3, 1, 8, 10, 4, 5, 6, 7, 9, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 10, 4, 5, 11]⟩, 922⟩, #v[0, 2, 3, 1, 9, 10, 4, 5, 6, 7, 8, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 922⟩, #v[1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[922]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 922) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 922) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 90) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 90) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 90) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 90) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 58) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 922 := by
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

end Chunk0967

namespace Chunk0968

def targetRow : Rows := [2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[3, 0, 1, 2, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 922⟩, #v[1, 2, 3, 0, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[3, 0, 1, 2, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 922⟩, #v[1, 2, 3, 0, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[3, 0, 1, 2, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 922⟩, #v[1, 2, 3, 0, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[3, 0, 1, 2, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 922⟩, #v[1, 2, 3, 0, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[3, 0, 1, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 922⟩, #v[1, 2, 3, 0, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[3, 0, 1, 2, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 922⟩, #v[1, 2, 3, 0, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[3, 0, 1, 2, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 922⟩, #v[1, 2, 3, 0, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[3, 0, 1, 2, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 922⟩, #v[1, 2, 3, 0, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[3, 0, 1, 2, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 922⟩, #v[1, 2, 3, 0, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[3, 0, 1, 2, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 922⟩, #v[1, 2, 3, 0, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[3, 0, 1, 2, 6, 4, 7, 8, 9, 5, 10, 11]⟩, 922⟩, #v[1, 2, 3, 0, 5, 9, 4, 6, 7, 8, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[3, 0, 1, 2, 6, 7, 4, 8, 9, 5, 10, 11]⟩, 922⟩, #v[1, 2, 3, 0, 6, 9, 4, 5, 7, 8, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[3, 0, 1, 2, 6, 7, 8, 4, 9, 5, 10, 11]⟩, 922⟩, #v[1, 2, 3, 0, 7, 9, 4, 5, 6, 8, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[3, 0, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 922⟩, #v[1, 2, 3, 0, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[3, 0, 1, 2, 4, 6, 7, 8, 9, 10, 5, 11]⟩, 922⟩, #v[1, 2, 3, 0, 4, 10, 5, 6, 7, 8, 9, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[3, 0, 1, 2, 6, 4, 7, 8, 9, 10, 5, 11]⟩, 922⟩, #v[1, 2, 3, 0, 5, 10, 4, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[922]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 922) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 922) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 90) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 90) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 90) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 90) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 58) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 922 := by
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

end Chunk0968

namespace Chunk0969

def targetRow : Rows := [2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[3, 0, 1, 2, 6, 7, 4, 8, 9, 10, 5, 11]⟩, 922⟩, #v[1, 2, 3, 0, 6, 10, 4, 5, 7, 8, 9, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[3, 0, 1, 2, 6, 7, 8, 4, 9, 10, 5, 11]⟩, 922⟩, #v[1, 2, 3, 0, 7, 10, 4, 5, 6, 8, 9, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[3, 0, 1, 2, 6, 7, 8, 9, 4, 10, 5, 11]⟩, 922⟩, #v[1, 2, 3, 0, 8, 10, 4, 5, 6, 7, 9, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[3, 0, 1, 2, 6, 7, 8, 9, 10, 4, 5, 11]⟩, 922⟩, #v[1, 2, 3, 0, 9, 10, 4, 5, 6, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[922]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 922) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 922) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 90) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 90) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 90) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 90) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 58) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 922 := by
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

end Chunk0969

namespace Chunk0970

def targetRow : Rows := [2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 923⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 923⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 923⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 923⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 923⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 923⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 923⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 923⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 923⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 923⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 923⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10, 11]⟩, 923⟩, #v[0, 1, 2, 3, 4, 6, 9, 5, 7, 8, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 9, 6, 10, 11]⟩, 923⟩, #v[0, 1, 2, 3, 5, 6, 9, 4, 7, 8, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10, 11]⟩, 923⟩, #v[0, 1, 2, 3, 4, 7, 9, 5, 6, 8, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 9, 6, 10, 11]⟩, 923⟩, #v[0, 1, 2, 3, 5, 7, 9, 4, 6, 8, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 9, 6, 10, 11]⟩, 923⟩, #v[0, 1, 2, 3, 6, 7, 9, 4, 5, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[923]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 923) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 923) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 91) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 91) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 91) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 91) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 923 := by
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

end Chunk0970

namespace Chunk0971

def targetRow : Rows := [2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]⟩, 923⟩, #v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 1, 2, 3, 7, 4, 8, 9, 5, 6, 10, 11]⟩, 923⟩, #v[0, 1, 2, 3, 5, 8, 9, 4, 6, 7, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 1, 2, 3, 7, 8, 4, 9, 5, 6, 10, 11]⟩, 923⟩, #v[0, 1, 2, 3, 6, 8, 9, 4, 5, 7, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11]⟩, 923⟩, #v[0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 923⟩, #v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6, 11]⟩, 923⟩, #v[0, 1, 2, 3, 4, 6, 10, 5, 7, 8, 9, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 9, 10, 6, 11]⟩, 923⟩, #v[0, 1, 2, 3, 5, 6, 10, 4, 7, 8, 9, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6, 11]⟩, 923⟩, #v[0, 1, 2, 3, 4, 7, 10, 5, 6, 8, 9, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 9, 10, 6, 11]⟩, 923⟩, #v[0, 1, 2, 3, 5, 7, 10, 4, 6, 8, 9, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 9, 10, 6, 11]⟩, 923⟩, #v[0, 1, 2, 3, 6, 7, 10, 4, 5, 8, 9, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6, 11]⟩, 923⟩, #v[0, 1, 2, 3, 4, 8, 10, 5, 6, 7, 9, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 1, 2, 3, 7, 4, 8, 9, 5, 10, 6, 11]⟩, 923⟩, #v[0, 1, 2, 3, 5, 8, 10, 4, 6, 7, 9, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 1, 2, 3, 7, 8, 4, 9, 5, 10, 6, 11]⟩, 923⟩, #v[0, 1, 2, 3, 6, 8, 10, 4, 5, 7, 9, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 7, 8, 9, 4, 5, 10, 6, 11]⟩, 923⟩, #v[0, 1, 2, 3, 7, 8, 10, 4, 5, 6, 9, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6, 11]⟩, 923⟩, #v[0, 1, 2, 3, 4, 9, 10, 5, 6, 7, 8, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 2, 3, 7, 4, 8, 9, 10, 5, 6, 11]⟩, 923⟩, #v[0, 1, 2, 3, 5, 9, 10, 4, 6, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[923]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 923) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 923) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 91) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 91) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 91) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 91) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 923 := by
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

end Chunk0971

namespace Chunk0972

def targetRow : Rows := [2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 2, 3, 7, 8, 4, 9, 10, 5, 6, 11]⟩, 923⟩, #v[0, 1, 2, 3, 6, 9, 10, 4, 5, 7, 8, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 3, 7, 8, 9, 4, 10, 5, 6, 11]⟩, 923⟩, #v[0, 1, 2, 3, 7, 9, 10, 4, 5, 6, 8, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 2, 3, 7, 8, 9, 10, 4, 5, 6, 11]⟩, 923⟩, #v[0, 1, 2, 3, 8, 9, 10, 4, 5, 6, 7, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 923⟩, #v[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 923⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[0, 1, 3, 2, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 923⟩, #v[0, 1, 3, 2, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 1, 3, 2, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 923⟩, #v[0, 1, 3, 2, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[0, 1, 3, 2, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 923⟩, #v[0, 1, 3, 2, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[0, 1, 3, 2, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 923⟩, #v[0, 1, 3, 2, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 1, 3, 2, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 923⟩, #v[0, 1, 3, 2, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 923⟩, #v[0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 1, 3, 2, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 923⟩, #v[0, 1, 3, 2, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 1, 3, 2, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 923⟩, #v[0, 1, 3, 2, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[0, 1, 3, 2, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 923⟩, #v[0, 1, 3, 2, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[0, 1, 3, 2, 4, 7, 5, 8, 9, 6, 10, 11]⟩, 923⟩, #v[0, 1, 3, 2, 4, 6, 9, 5, 7, 8, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[0, 1, 3, 2, 7, 4, 5, 8, 9, 6, 10, 11]⟩, 923⟩, #v[0, 1, 3, 2, 5, 6, 9, 4, 7, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[923]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 923) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 923) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 91) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 91) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 91) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 91) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 923 := by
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

end Chunk0972

namespace Chunk0973

def targetRow : Rows := [2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[0, 1, 3, 2, 4, 7, 8, 5, 9, 6, 10, 11]⟩, 923⟩, #v[0, 1, 3, 2, 4, 7, 9, 5, 6, 8, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 1, 3, 2, 7, 4, 8, 5, 9, 6, 10, 11]⟩, 923⟩, #v[0, 1, 3, 2, 5, 7, 9, 4, 6, 8, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 1, 3, 2, 7, 8, 4, 5, 9, 6, 10, 11]⟩, 923⟩, #v[0, 1, 3, 2, 6, 7, 9, 4, 5, 8, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 1, 3, 2, 4, 7, 8, 9, 5, 6, 10, 11]⟩, 923⟩, #v[0, 1, 3, 2, 4, 8, 9, 5, 6, 7, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 1, 3, 2, 7, 4, 8, 9, 5, 6, 10, 11]⟩, 923⟩, #v[0, 1, 3, 2, 5, 8, 9, 4, 6, 7, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 1, 3, 2, 7, 8, 4, 9, 5, 6, 10, 11]⟩, 923⟩, #v[0, 1, 3, 2, 6, 8, 9, 4, 5, 7, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 3, 2, 7, 8, 9, 4, 5, 6, 10, 11]⟩, 923⟩, #v[0, 1, 3, 2, 7, 8, 9, 4, 5, 6, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[0, 1, 3, 2, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 923⟩, #v[0, 1, 3, 2, 4, 5, 10, 6, 7, 8, 9, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[0, 1, 3, 2, 4, 7, 5, 8, 9, 10, 6, 11]⟩, 923⟩, #v[0, 1, 3, 2, 4, 6, 10, 5, 7, 8, 9, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[0, 1, 3, 2, 7, 4, 5, 8, 9, 10, 6, 11]⟩, 923⟩, #v[0, 1, 3, 2, 5, 6, 10, 4, 7, 8, 9, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[0, 1, 3, 2, 4, 7, 8, 5, 9, 10, 6, 11]⟩, 923⟩, #v[0, 1, 3, 2, 4, 7, 10, 5, 6, 8, 9, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 1, 3, 2, 7, 4, 8, 5, 9, 10, 6, 11]⟩, 923⟩, #v[0, 1, 3, 2, 5, 7, 10, 4, 6, 8, 9, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 1, 3, 2, 7, 8, 4, 5, 9, 10, 6, 11]⟩, 923⟩, #v[0, 1, 3, 2, 6, 7, 10, 4, 5, 8, 9, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 1, 3, 2, 4, 7, 8, 9, 5, 10, 6, 11]⟩, 923⟩, #v[0, 1, 3, 2, 4, 8, 10, 5, 6, 7, 9, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 1, 3, 2, 7, 4, 8, 9, 5, 10, 6, 11]⟩, 923⟩, #v[0, 1, 3, 2, 5, 8, 10, 4, 6, 7, 9, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 1, 3, 2, 7, 8, 4, 9, 5, 10, 6, 11]⟩, 923⟩, #v[0, 1, 3, 2, 6, 8, 10, 4, 5, 7, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[923]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 923) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 923) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 91) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 91) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 91) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 91) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 923 := by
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

end Chunk0973

namespace Chunk0974

def targetRow : Rows := [2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 3, 2, 7, 8, 9, 4, 5, 10, 6, 11]⟩, 923⟩, #v[0, 1, 3, 2, 7, 8, 10, 4, 5, 6, 9, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 1, 3, 2, 4, 7, 8, 9, 10, 5, 6, 11]⟩, 923⟩, #v[0, 1, 3, 2, 4, 9, 10, 5, 6, 7, 8, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 3, 2, 7, 4, 8, 9, 10, 5, 6, 11]⟩, 923⟩, #v[0, 1, 3, 2, 5, 9, 10, 4, 6, 7, 8, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 3, 2, 7, 8, 4, 9, 10, 5, 6, 11]⟩, 923⟩, #v[0, 1, 3, 2, 6, 9, 10, 4, 5, 7, 8, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 3, 2, 7, 8, 9, 4, 10, 5, 6, 11]⟩, 923⟩, #v[0, 1, 3, 2, 7, 9, 10, 4, 5, 6, 8, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 3, 2, 7, 8, 9, 10, 4, 5, 6, 11]⟩, 923⟩, #v[0, 1, 3, 2, 8, 9, 10, 4, 5, 6, 7, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 923⟩, #v[0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 3, 1, 2, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 923⟩, #v[0, 2, 3, 1, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[0, 3, 1, 2, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 923⟩, #v[0, 2, 3, 1, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 3, 1, 2, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 923⟩, #v[0, 2, 3, 1, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[0, 3, 1, 2, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 923⟩, #v[0, 2, 3, 1, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[0, 3, 1, 2, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 923⟩, #v[0, 2, 3, 1, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 3, 1, 2, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 923⟩, #v[0, 2, 3, 1, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[0, 3, 1, 2, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 923⟩, #v[0, 2, 3, 1, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 3, 1, 2, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 923⟩, #v[0, 2, 3, 1, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 3, 1, 2, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 923⟩, #v[0, 2, 3, 1, 6, 7, 8, 4, 5, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[923]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 923) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 923) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 91) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 91) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 91) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 91) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 923 := by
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

end Chunk0974

namespace Chunk0975

def targetRow : Rows := [2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[0, 3, 1, 2, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 923⟩, #v[0, 2, 3, 1, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[0, 3, 1, 2, 4, 7, 5, 8, 9, 6, 10, 11]⟩, 923⟩, #v[0, 2, 3, 1, 4, 6, 9, 5, 7, 8, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[0, 3, 1, 2, 7, 4, 5, 8, 9, 6, 10, 11]⟩, 923⟩, #v[0, 2, 3, 1, 5, 6, 9, 4, 7, 8, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[0, 3, 1, 2, 4, 7, 8, 5, 9, 6, 10, 11]⟩, 923⟩, #v[0, 2, 3, 1, 4, 7, 9, 5, 6, 8, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 3, 1, 2, 7, 4, 8, 5, 9, 6, 10, 11]⟩, 923⟩, #v[0, 2, 3, 1, 5, 7, 9, 4, 6, 8, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 3, 1, 2, 7, 8, 4, 5, 9, 6, 10, 11]⟩, 923⟩, #v[0, 2, 3, 1, 6, 7, 9, 4, 5, 8, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 3, 1, 2, 4, 7, 8, 9, 5, 6, 10, 11]⟩, 923⟩, #v[0, 2, 3, 1, 4, 8, 9, 5, 6, 7, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 3, 1, 2, 7, 4, 8, 9, 5, 6, 10, 11]⟩, 923⟩, #v[0, 2, 3, 1, 5, 8, 9, 4, 6, 7, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 3, 1, 2, 7, 8, 4, 9, 5, 6, 10, 11]⟩, 923⟩, #v[0, 2, 3, 1, 6, 8, 9, 4, 5, 7, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 3, 1, 2, 7, 8, 9, 4, 5, 6, 10, 11]⟩, 923⟩, #v[0, 2, 3, 1, 7, 8, 9, 4, 5, 6, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[0, 3, 1, 2, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 923⟩, #v[0, 2, 3, 1, 4, 5, 10, 6, 7, 8, 9, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[0, 3, 1, 2, 4, 7, 5, 8, 9, 10, 6, 11]⟩, 923⟩, #v[0, 2, 3, 1, 4, 6, 10, 5, 7, 8, 9, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[0, 3, 1, 2, 7, 4, 5, 8, 9, 10, 6, 11]⟩, 923⟩, #v[0, 2, 3, 1, 5, 6, 10, 4, 7, 8, 9, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[0, 3, 1, 2, 4, 7, 8, 5, 9, 10, 6, 11]⟩, 923⟩, #v[0, 2, 3, 1, 4, 7, 10, 5, 6, 8, 9, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 3, 1, 2, 7, 4, 8, 5, 9, 10, 6, 11]⟩, 923⟩, #v[0, 2, 3, 1, 5, 7, 10, 4, 6, 8, 9, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 3, 1, 2, 7, 8, 4, 5, 9, 10, 6, 11]⟩, 923⟩, #v[0, 2, 3, 1, 6, 7, 10, 4, 5, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[923]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 923) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 923) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 91) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 91) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 91) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 91) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 923 := by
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

end Chunk0975

namespace Chunk0976

def targetRow : Rows := [2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 3, 1, 2, 4, 7, 8, 9, 5, 10, 6, 11]⟩, 923⟩, #v[0, 2, 3, 1, 4, 8, 10, 5, 6, 7, 9, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 3, 1, 2, 7, 4, 8, 9, 5, 10, 6, 11]⟩, 923⟩, #v[0, 2, 3, 1, 5, 8, 10, 4, 6, 7, 9, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 3, 1, 2, 7, 8, 4, 9, 5, 10, 6, 11]⟩, 923⟩, #v[0, 2, 3, 1, 6, 8, 10, 4, 5, 7, 9, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 3, 1, 2, 7, 8, 9, 4, 5, 10, 6, 11]⟩, 923⟩, #v[0, 2, 3, 1, 7, 8, 10, 4, 5, 6, 9, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 3, 1, 2, 4, 7, 8, 9, 10, 5, 6, 11]⟩, 923⟩, #v[0, 2, 3, 1, 4, 9, 10, 5, 6, 7, 8, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 3, 1, 2, 7, 4, 8, 9, 10, 5, 6, 11]⟩, 923⟩, #v[0, 2, 3, 1, 5, 9, 10, 4, 6, 7, 8, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 3, 1, 2, 7, 8, 4, 9, 10, 5, 6, 11]⟩, 923⟩, #v[0, 2, 3, 1, 6, 9, 10, 4, 5, 7, 8, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 3, 1, 2, 7, 8, 9, 4, 10, 5, 6, 11]⟩, 923⟩, #v[0, 2, 3, 1, 7, 9, 10, 4, 5, 6, 8, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 3, 1, 2, 7, 8, 9, 10, 4, 5, 6, 11]⟩, 923⟩, #v[0, 2, 3, 1, 8, 9, 10, 4, 5, 6, 7, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 923⟩, #v[1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[3, 0, 1, 2, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 923⟩, #v[1, 2, 3, 0, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[3, 0, 1, 2, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 923⟩, #v[1, 2, 3, 0, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[3, 0, 1, 2, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 923⟩, #v[1, 2, 3, 0, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[3, 0, 1, 2, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 923⟩, #v[1, 2, 3, 0, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[3, 0, 1, 2, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 923⟩, #v[1, 2, 3, 0, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[3, 0, 1, 2, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 923⟩, #v[1, 2, 3, 0, 5, 6, 8, 4, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[923]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 923) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 923) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 91) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 91) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 91) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 91) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 923 := by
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

end Chunk0976

namespace Chunk0977

def targetRow : Rows := [2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[3, 0, 1, 2, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 923⟩, #v[1, 2, 3, 0, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[3, 0, 1, 2, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 923⟩, #v[1, 2, 3, 0, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[3, 0, 1, 2, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 923⟩, #v[1, 2, 3, 0, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[3, 0, 1, 2, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 923⟩, #v[1, 2, 3, 0, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[3, 0, 1, 2, 4, 7, 5, 8, 9, 6, 10, 11]⟩, 923⟩, #v[1, 2, 3, 0, 4, 6, 9, 5, 7, 8, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[3, 0, 1, 2, 7, 4, 5, 8, 9, 6, 10, 11]⟩, 923⟩, #v[1, 2, 3, 0, 5, 6, 9, 4, 7, 8, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[3, 0, 1, 2, 4, 7, 8, 5, 9, 6, 10, 11]⟩, 923⟩, #v[1, 2, 3, 0, 4, 7, 9, 5, 6, 8, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[3, 0, 1, 2, 7, 4, 8, 5, 9, 6, 10, 11]⟩, 923⟩, #v[1, 2, 3, 0, 5, 7, 9, 4, 6, 8, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[3, 0, 1, 2, 7, 8, 4, 5, 9, 6, 10, 11]⟩, 923⟩, #v[1, 2, 3, 0, 6, 7, 9, 4, 5, 8, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[3, 0, 1, 2, 4, 7, 8, 9, 5, 6, 10, 11]⟩, 923⟩, #v[1, 2, 3, 0, 4, 8, 9, 5, 6, 7, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[3, 0, 1, 2, 7, 4, 8, 9, 5, 6, 10, 11]⟩, 923⟩, #v[1, 2, 3, 0, 5, 8, 9, 4, 6, 7, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[3, 0, 1, 2, 7, 8, 4, 9, 5, 6, 10, 11]⟩, 923⟩, #v[1, 2, 3, 0, 6, 8, 9, 4, 5, 7, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[3, 0, 1, 2, 7, 8, 9, 4, 5, 6, 10, 11]⟩, 923⟩, #v[1, 2, 3, 0, 7, 8, 9, 4, 5, 6, 10, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[3, 0, 1, 2, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 923⟩, #v[1, 2, 3, 0, 4, 5, 10, 6, 7, 8, 9, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[3, 0, 1, 2, 4, 7, 5, 8, 9, 10, 6, 11]⟩, 923⟩, #v[1, 2, 3, 0, 4, 6, 10, 5, 7, 8, 9, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[3, 0, 1, 2, 7, 4, 5, 8, 9, 10, 6, 11]⟩, 923⟩, #v[1, 2, 3, 0, 5, 6, 10, 4, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[923]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 923) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 923) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 91) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 91) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 91) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 91) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 923 := by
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

end Chunk0977

namespace Chunk0978

def targetRow : Rows := [2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[3, 0, 1, 2, 4, 7, 8, 5, 9, 10, 6, 11]⟩, 923⟩, #v[1, 2, 3, 0, 4, 7, 10, 5, 6, 8, 9, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[3, 0, 1, 2, 7, 4, 8, 5, 9, 10, 6, 11]⟩, 923⟩, #v[1, 2, 3, 0, 5, 7, 10, 4, 6, 8, 9, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[3, 0, 1, 2, 7, 8, 4, 5, 9, 10, 6, 11]⟩, 923⟩, #v[1, 2, 3, 0, 6, 7, 10, 4, 5, 8, 9, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[3, 0, 1, 2, 4, 7, 8, 9, 5, 10, 6, 11]⟩, 923⟩, #v[1, 2, 3, 0, 4, 8, 10, 5, 6, 7, 9, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[3, 0, 1, 2, 7, 4, 8, 9, 5, 10, 6, 11]⟩, 923⟩, #v[1, 2, 3, 0, 5, 8, 10, 4, 6, 7, 9, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[3, 0, 1, 2, 7, 8, 4, 9, 5, 10, 6, 11]⟩, 923⟩, #v[1, 2, 3, 0, 6, 8, 10, 4, 5, 7, 9, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[3, 0, 1, 2, 7, 8, 9, 4, 5, 10, 6, 11]⟩, 923⟩, #v[1, 2, 3, 0, 7, 8, 10, 4, 5, 6, 9, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[3, 0, 1, 2, 4, 7, 8, 9, 10, 5, 6, 11]⟩, 923⟩, #v[1, 2, 3, 0, 4, 9, 10, 5, 6, 7, 8, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[3, 0, 1, 2, 7, 4, 8, 9, 10, 5, 6, 11]⟩, 923⟩, #v[1, 2, 3, 0, 5, 9, 10, 4, 6, 7, 8, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[3, 0, 1, 2, 7, 8, 4, 9, 10, 5, 6, 11]⟩, 923⟩, #v[1, 2, 3, 0, 6, 9, 10, 4, 5, 7, 8, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[3, 0, 1, 2, 7, 8, 9, 4, 10, 5, 6, 11]⟩, 923⟩, #v[1, 2, 3, 0, 7, 9, 10, 4, 5, 6, 8, 11]), (⟨[4080, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[3, 0, 1, 2, 7, 8, 9, 10, 4, 5, 6, 11]⟩, 923⟩, #v[1, 2, 3, 0, 8, 9, 10, 4, 5, 6, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[923]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 923) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 923) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 91) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 91) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 91) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 91) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 923 := by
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

end Chunk0978

namespace Chunk0979

def targetRow : Rows := [2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 924⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 924⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 924⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 924⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 924⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 924⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 924⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10, 11]⟩, 924⟩, #v[0, 1, 2, 3, 4, 6, 7, 9, 5, 8, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 9, 7, 10, 11]⟩, 924⟩, #v[0, 1, 2, 3, 5, 6, 7, 9, 4, 8, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 924⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10, 11]⟩, 924⟩, #v[0, 1, 2, 3, 4, 6, 8, 9, 5, 7, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 1, 2, 3, 8, 4, 5, 9, 6, 7, 10, 11]⟩, 924⟩, #v[0, 1, 2, 3, 5, 6, 8, 9, 4, 7, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]⟩, 924⟩, #v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 1, 2, 3, 8, 4, 9, 5, 6, 7, 10, 11]⟩, 924⟩, #v[0, 1, 2, 3, 5, 7, 8, 9, 4, 6, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 1, 2, 3, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 924⟩, #v[0, 1, 2, 3, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 924⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[924]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 924) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 924) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 92) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 92) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 92) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 92) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 60) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 924 := by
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

end Chunk0979

namespace Chunk0980

def targetRow : Rows := [2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7, 11]⟩, 924⟩, #v[0, 1, 2, 3, 4, 5, 7, 10, 6, 8, 9, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7, 11]⟩, 924⟩, #v[0, 1, 2, 3, 4, 6, 7, 10, 5, 8, 9, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 9, 10, 7, 11]⟩, 924⟩, #v[0, 1, 2, 3, 5, 6, 7, 10, 4, 8, 9, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7, 11]⟩, 924⟩, #v[0, 1, 2, 3, 4, 5, 8, 10, 6, 7, 9, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7, 11]⟩, 924⟩, #v[0, 1, 2, 3, 4, 6, 8, 10, 5, 7, 9, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 1, 2, 3, 8, 4, 5, 9, 6, 10, 7, 11]⟩, 924⟩, #v[0, 1, 2, 3, 5, 6, 8, 10, 4, 7, 9, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7, 11]⟩, 924⟩, #v[0, 1, 2, 3, 4, 7, 8, 10, 5, 6, 9, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 1, 2, 3, 8, 4, 9, 5, 6, 10, 7, 11]⟩, 924⟩, #v[0, 1, 2, 3, 5, 7, 8, 10, 4, 6, 9, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 2, 3, 8, 9, 4, 5, 6, 10, 7, 11]⟩, 924⟩, #v[0, 1, 2, 3, 6, 7, 8, 10, 4, 5, 9, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11]⟩, 924⟩, #v[0, 1, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7, 11]⟩, 924⟩, #v[0, 1, 2, 3, 4, 6, 9, 10, 5, 7, 8, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 1, 2, 3, 8, 4, 5, 9, 10, 6, 7, 11]⟩, 924⟩, #v[0, 1, 2, 3, 5, 6, 9, 10, 4, 7, 8, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7, 11]⟩, 924⟩, #v[0, 1, 2, 3, 4, 7, 9, 10, 5, 6, 8, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 1, 2, 3, 8, 4, 9, 5, 10, 6, 7, 11]⟩, 924⟩, #v[0, 1, 2, 3, 5, 7, 9, 10, 4, 6, 8, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 1, 2, 3, 8, 9, 4, 5, 10, 6, 7, 11]⟩, 924⟩, #v[0, 1, 2, 3, 6, 7, 9, 10, 4, 5, 8, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7, 11]⟩, 924⟩, #v[0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[924]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 924) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 924) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 92) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 92) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 92) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 92) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 60) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 924 := by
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

end Chunk0980

namespace Chunk0981

def targetRow : Rows := [2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 1, 2, 3, 8, 4, 9, 10, 5, 6, 7, 11]⟩, 924⟩, #v[0, 1, 2, 3, 5, 8, 9, 10, 4, 6, 7, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 1, 2, 3, 8, 9, 4, 10, 5, 6, 7, 11]⟩, 924⟩, #v[0, 1, 2, 3, 6, 8, 9, 10, 4, 5, 7, 11]), (⟨[2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 3, 8, 9, 10, 4, 5, 6, 7, 11]⟩, 924⟩, #v[0, 1, 2, 3, 7, 8, 9, 10, 4, 5, 6, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 924⟩, #v[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 924⟩, #v[0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[0, 1, 3, 2, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 924⟩, #v[0, 1, 3, 2, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[0, 1, 3, 2, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 924⟩, #v[0, 1, 3, 2, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 1, 3, 2, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 924⟩, #v[0, 1, 3, 2, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[0, 1, 3, 2, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 924⟩, #v[0, 1, 3, 2, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[0, 1, 3, 2, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 924⟩, #v[0, 1, 3, 2, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[0, 1, 3, 2, 4, 8, 5, 6, 9, 7, 10, 11]⟩, 924⟩, #v[0, 1, 3, 2, 4, 6, 7, 9, 5, 8, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 1, 3, 2, 8, 4, 5, 6, 9, 7, 10, 11]⟩, 924⟩, #v[0, 1, 3, 2, 5, 6, 7, 9, 4, 8, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 1, 3, 2, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 924⟩, #v[0, 1, 3, 2, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[0, 1, 3, 2, 4, 8, 5, 9, 6, 7, 10, 11]⟩, 924⟩, #v[0, 1, 3, 2, 4, 6, 8, 9, 5, 7, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 1, 3, 2, 8, 4, 5, 9, 6, 7, 10, 11]⟩, 924⟩, #v[0, 1, 3, 2, 5, 6, 8, 9, 4, 7, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[0, 1, 3, 2, 4, 8, 9, 5, 6, 7, 10, 11]⟩, 924⟩, #v[0, 1, 3, 2, 4, 7, 8, 9, 5, 6, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[924]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 924) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 924) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 92) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 92) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 92) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 92) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 60) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 924 := by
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

end Chunk0981

namespace Chunk0982

def targetRow : Rows := [2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 1, 3, 2, 8, 4, 9, 5, 6, 7, 10, 11]⟩, 924⟩, #v[0, 1, 3, 2, 5, 7, 8, 9, 4, 6, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 1, 3, 2, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 924⟩, #v[0, 1, 3, 2, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[0, 1, 3, 2, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 924⟩, #v[0, 1, 3, 2, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[0, 1, 3, 2, 4, 5, 8, 6, 9, 10, 7, 11]⟩, 924⟩, #v[0, 1, 3, 2, 4, 5, 7, 10, 6, 8, 9, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[0, 1, 3, 2, 4, 8, 5, 6, 9, 10, 7, 11]⟩, 924⟩, #v[0, 1, 3, 2, 4, 6, 7, 10, 5, 8, 9, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 1, 3, 2, 8, 4, 5, 6, 9, 10, 7, 11]⟩, 924⟩, #v[0, 1, 3, 2, 5, 6, 7, 10, 4, 8, 9, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 1, 3, 2, 4, 5, 8, 9, 6, 10, 7, 11]⟩, 924⟩, #v[0, 1, 3, 2, 4, 5, 8, 10, 6, 7, 9, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[0, 1, 3, 2, 4, 8, 5, 9, 6, 10, 7, 11]⟩, 924⟩, #v[0, 1, 3, 2, 4, 6, 8, 10, 5, 7, 9, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 1, 3, 2, 8, 4, 5, 9, 6, 10, 7, 11]⟩, 924⟩, #v[0, 1, 3, 2, 5, 6, 8, 10, 4, 7, 9, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[0, 1, 3, 2, 4, 8, 9, 5, 6, 10, 7, 11]⟩, 924⟩, #v[0, 1, 3, 2, 4, 7, 8, 10, 5, 6, 9, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 1, 3, 2, 8, 4, 9, 5, 6, 10, 7, 11]⟩, 924⟩, #v[0, 1, 3, 2, 5, 7, 8, 10, 4, 6, 9, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 3, 2, 8, 9, 4, 5, 6, 10, 7, 11]⟩, 924⟩, #v[0, 1, 3, 2, 6, 7, 8, 10, 4, 5, 9, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 1, 3, 2, 4, 5, 8, 9, 10, 6, 7, 11]⟩, 924⟩, #v[0, 1, 3, 2, 4, 5, 9, 10, 6, 7, 8, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[0, 1, 3, 2, 4, 8, 5, 9, 10, 6, 7, 11]⟩, 924⟩, #v[0, 1, 3, 2, 4, 6, 9, 10, 5, 7, 8, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 1, 3, 2, 8, 4, 5, 9, 10, 6, 7, 11]⟩, 924⟩, #v[0, 1, 3, 2, 5, 6, 9, 10, 4, 7, 8, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[0, 1, 3, 2, 4, 8, 9, 5, 10, 6, 7, 11]⟩, 924⟩, #v[0, 1, 3, 2, 4, 7, 9, 10, 5, 6, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[924]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 924) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 924) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 92) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 92) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 92) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 92) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 60) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 924 := by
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

end Chunk0982

namespace Chunk0983

def targetRow : Rows := [2032, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 1, 3, 2, 8, 4, 9, 5, 10, 6, 7, 11]⟩, 924⟩, #v[0, 1, 3, 2, 5, 7, 9, 10, 4, 6, 8, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 1, 3, 2, 8, 9, 4, 5, 10, 6, 7, 11]⟩, 924⟩, #v[0, 1, 3, 2, 6, 7, 9, 10, 4, 5, 8, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[0, 1, 3, 2, 4, 8, 9, 10, 5, 6, 7, 11]⟩, 924⟩, #v[0, 1, 3, 2, 4, 8, 9, 10, 5, 6, 7, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 1, 3, 2, 8, 4, 9, 10, 5, 6, 7, 11]⟩, 924⟩, #v[0, 1, 3, 2, 5, 8, 9, 10, 4, 6, 7, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 1, 3, 2, 8, 9, 4, 10, 5, 6, 7, 11]⟩, 924⟩, #v[0, 1, 3, 2, 6, 8, 9, 10, 4, 5, 7, 11]), (⟨[2032, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 3, 2, 8, 9, 10, 4, 5, 6, 7, 11]⟩, 924⟩, #v[0, 1, 3, 2, 7, 8, 9, 10, 4, 5, 6, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 924⟩, #v[0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[0, 3, 1, 2, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 924⟩, #v[0, 2, 3, 1, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[0, 3, 1, 2, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 924⟩, #v[0, 2, 3, 1, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[0, 3, 1, 2, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 924⟩, #v[0, 2, 3, 1, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 3, 1, 2, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 924⟩, #v[0, 2, 3, 1, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[0, 3, 1, 2, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 924⟩, #v[0, 2, 3, 1, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[0, 3, 1, 2, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 924⟩, #v[0, 2, 3, 1, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[0, 3, 1, 2, 4, 8, 5, 6, 9, 7, 10, 11]⟩, 924⟩, #v[0, 2, 3, 1, 4, 6, 7, 9, 5, 8, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 3, 1, 2, 8, 4, 5, 6, 9, 7, 10, 11]⟩, 924⟩, #v[0, 2, 3, 1, 5, 6, 7, 9, 4, 8, 10, 11]), (⟨[2032, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 3, 1, 2, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 924⟩, #v[0, 2, 3, 1, 4, 5, 8, 9, 6, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[924]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 924) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 924) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 92) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexLeft modelSplit26_32Length (i := 92) (by decide)]
  unfold modelSplit26_32
  rw [modelIndexLeft modelSplit26_29Length (i := 92) (by decide)]
  unfold modelSplit26_29
  rw [modelIndexRight modelLeaf26Length (i := 92) (by decide)]
  unfold modelSplit27_29
  rw [modelIndexRight modelLeaf27Length (i := 60) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 924 := by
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

end Chunk0983

#print axioms Chunk0960.target_located
#print axioms Chunk0960.route_verified
#print axioms Chunk0961.target_located
#print axioms Chunk0961.route_verified
#print axioms Chunk0962.target_located
#print axioms Chunk0962.route_verified
#print axioms Chunk0963.target_located
#print axioms Chunk0963.route_verified
#print axioms Chunk0964.target_located
#print axioms Chunk0964.route_verified
#print axioms Chunk0965.target_located
#print axioms Chunk0965.route_verified
#print axioms Chunk0966.target_located
#print axioms Chunk0966.route_verified
#print axioms Chunk0967.target_located
#print axioms Chunk0967.route_verified
#print axioms Chunk0968.target_located
#print axioms Chunk0968.route_verified
#print axioms Chunk0969.target_located
#print axioms Chunk0969.route_verified
#print axioms Chunk0970.target_located
#print axioms Chunk0970.route_verified
#print axioms Chunk0971.target_located
#print axioms Chunk0971.route_verified
#print axioms Chunk0972.target_located
#print axioms Chunk0972.route_verified
#print axioms Chunk0973.target_located
#print axioms Chunk0973.route_verified
#print axioms Chunk0974.target_located
#print axioms Chunk0974.route_verified
#print axioms Chunk0975.target_located
#print axioms Chunk0975.route_verified
#print axioms Chunk0976.target_located
#print axioms Chunk0976.route_verified
#print axioms Chunk0977.target_located
#print axioms Chunk0977.route_verified
#print axioms Chunk0978.target_located
#print axioms Chunk0978.route_verified
#print axioms Chunk0979.target_located
#print axioms Chunk0979.route_verified
#print axioms Chunk0980.target_located
#print axioms Chunk0980.route_verified
#print axioms Chunk0981.target_located
#print axioms Chunk0981.route_verified
#print axioms Chunk0982.target_located
#print axioms Chunk0982.route_verified
#print axioms Chunk0983.target_located
#print axioms Chunk0983.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
