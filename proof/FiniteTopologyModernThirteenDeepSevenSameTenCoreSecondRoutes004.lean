module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0096

def targetRow : Rows := [1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 91⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 91⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 91⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 91⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 91⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]⟩, 91⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 512], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 9, 3, 10, 11]⟩, 91⟩, #v[0, 1, 2, 9, 3, 4, 5, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 1016], ⟨#v[1, 2, 10, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 91⟩, #v[11, 0, 1, 3, 4, 5, 6, 7, 8, 9, 2, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[91]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 91) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 91) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 91) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 91) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 91) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexLeft modelLeaf02Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 91 := by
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

end Chunk0096

namespace Chunk0097

def targetRow : Rows := [1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 92⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 92⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 92⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 92⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 80], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 92⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 96], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 92⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 92⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 144], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 92⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 160], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 92⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 192], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 92⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 264], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 92⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 272], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 10, 11]⟩, 92⟩, #v[0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 288], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 10, 11]⟩, 92⟩, #v[0, 1, 2, 5, 8, 3, 4, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 320], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 10, 11]⟩, 92⟩, #v[0, 1, 2, 6, 8, 3, 4, 5, 7, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 384], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 10, 11]⟩, 92⟩, #v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 520], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 92⟩, #v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[92]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 92) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 92) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 92) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 92) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 92) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexLeft modelLeaf02Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 92 := by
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

end Chunk0097

namespace Chunk0098

def targetRow : Rows := [1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 528], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 9, 4, 10, 11]⟩, 92⟩, #v[0, 1, 2, 4, 9, 3, 5, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 544], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 9, 4, 10, 11]⟩, 92⟩, #v[0, 1, 2, 5, 9, 3, 4, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 576], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 9, 4, 10, 11]⟩, 92⟩, #v[0, 1, 2, 6, 9, 3, 4, 5, 7, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 640], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 9, 4, 10, 11]⟩, 92⟩, #v[0, 1, 2, 7, 9, 3, 4, 5, 6, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 768], ⟨#v[0, 1, 2, 5, 6, 7, 8, 9, 3, 4, 10, 11]⟩, 92⟩, #v[0, 1, 2, 8, 9, 3, 4, 5, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 1016], ⟨#v[1, 2, 10, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 92⟩, #v[11, 0, 1, 3, 4, 5, 6, 7, 8, 9, 2, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[92]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 92) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 92) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 92) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 92) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 92) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexLeft modelLeaf02Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 92 := by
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

end Chunk0098

namespace Chunk0099

def targetRow : Rows := [1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 93⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 93⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 93⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 93⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 93⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 93⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 93⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 93⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 93⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 93⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 280], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 93⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 296], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 93⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 304], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 10, 11]⟩, 93⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 328], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 93⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 336], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 10, 11]⟩, 93⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 352], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 10, 11]⟩, 93⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[93]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 93) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 93) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 93) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 93) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 93) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexLeft modelLeaf02Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 93 := by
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

end Chunk0099

namespace Chunk0100

def targetRow : Rows := [1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 392], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 93⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 400], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 10, 11]⟩, 93⟩, #v[0, 1, 2, 4, 7, 8, 3, 5, 6, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 416], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 10, 11]⟩, 93⟩, #v[0, 1, 2, 5, 7, 8, 3, 4, 6, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 448], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11]⟩, 93⟩, #v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 536], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 93⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 552], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 9, 5, 10, 11]⟩, 93⟩, #v[0, 1, 2, 3, 5, 9, 4, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 560], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 9, 5, 10, 11]⟩, 93⟩, #v[0, 1, 2, 4, 5, 9, 3, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 584], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 9, 5, 10, 11]⟩, 93⟩, #v[0, 1, 2, 3, 6, 9, 4, 5, 7, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 592], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 9, 5, 10, 11]⟩, 93⟩, #v[0, 1, 2, 4, 6, 9, 3, 5, 7, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 608], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 9, 5, 10, 11]⟩, 93⟩, #v[0, 1, 2, 5, 6, 9, 3, 4, 7, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 648], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 9, 5, 10, 11]⟩, 93⟩, #v[0, 1, 2, 3, 7, 9, 4, 5, 6, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 656], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 9, 5, 10, 11]⟩, 93⟩, #v[0, 1, 2, 4, 7, 9, 3, 5, 6, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 672], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 9, 5, 10, 11]⟩, 93⟩, #v[0, 1, 2, 5, 7, 9, 3, 4, 6, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 704], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 9, 5, 10, 11]⟩, 93⟩, #v[0, 1, 2, 6, 7, 9, 3, 4, 5, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 776], ⟨#v[0, 1, 2, 3, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 93⟩, #v[0, 1, 2, 3, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 784], ⟨#v[0, 1, 2, 6, 3, 7, 8, 9, 4, 5, 10, 11]⟩, 93⟩, #v[0, 1, 2, 4, 8, 9, 3, 5, 6, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[93]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 93) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 93) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 93) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 93) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 93) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexLeft modelLeaf02Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 93 := by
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

end Chunk0100

namespace Chunk0101

def targetRow : Rows := [1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 800], ⟨#v[0, 1, 2, 6, 7, 3, 8, 9, 4, 5, 10, 11]⟩, 93⟩, #v[0, 1, 2, 5, 8, 9, 3, 4, 6, 7, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 832], ⟨#v[0, 1, 2, 6, 7, 8, 3, 9, 4, 5, 10, 11]⟩, 93⟩, #v[0, 1, 2, 6, 8, 9, 3, 4, 5, 7, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 896], ⟨#v[0, 1, 2, 6, 7, 8, 9, 3, 4, 5, 10, 11]⟩, 93⟩, #v[0, 1, 2, 7, 8, 9, 3, 4, 5, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 1016], ⟨#v[1, 2, 10, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 93⟩, #v[11, 0, 1, 3, 4, 5, 6, 7, 8, 9, 2, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[93]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 93) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 93) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 93) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 93) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 93) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexLeft modelLeaf02Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 93 := by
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

end Chunk0101

namespace Chunk0102

def targetRow : Rows := [1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 94⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 94⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 94⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 94⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 94⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 312], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 94⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 344], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 94⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 360], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 94⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 368], ⟨#v[0, 1, 2, 7, 3, 4, 5, 8, 6, 9, 10, 11]⟩, 94⟩, #v[0, 1, 2, 4, 5, 6, 8, 3, 7, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 408], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 94⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 424], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 94⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 432], ⟨#v[0, 1, 2, 7, 3, 4, 8, 5, 6, 9, 10, 11]⟩, 94⟩, #v[0, 1, 2, 4, 5, 7, 8, 3, 6, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 456], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 94⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 464], ⟨#v[0, 1, 2, 7, 3, 8, 4, 5, 6, 9, 10, 11]⟩, 94⟩, #v[0, 1, 2, 4, 6, 7, 8, 3, 5, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 480], ⟨#v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 10, 11]⟩, 94⟩, #v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 568], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 94⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[94]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 94) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 94) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 94) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 94) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 94) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexLeft modelLeaf02Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 94 := by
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

end Chunk0102

namespace Chunk0103

def targetRow : Rows := [1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 600], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10, 11]⟩, 94⟩, #v[0, 1, 2, 3, 4, 6, 9, 5, 7, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 616], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 9, 6, 10, 11]⟩, 94⟩, #v[0, 1, 2, 3, 5, 6, 9, 4, 7, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 624], ⟨#v[0, 1, 2, 7, 3, 4, 5, 8, 9, 6, 10, 11]⟩, 94⟩, #v[0, 1, 2, 4, 5, 6, 9, 3, 7, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 664], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10, 11]⟩, 94⟩, #v[0, 1, 2, 3, 4, 7, 9, 5, 6, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 680], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 9, 6, 10, 11]⟩, 94⟩, #v[0, 1, 2, 3, 5, 7, 9, 4, 6, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 688], ⟨#v[0, 1, 2, 7, 3, 4, 8, 5, 9, 6, 10, 11]⟩, 94⟩, #v[0, 1, 2, 4, 5, 7, 9, 3, 6, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 712], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 9, 6, 10, 11]⟩, 94⟩, #v[0, 1, 2, 3, 6, 7, 9, 4, 5, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 720], ⟨#v[0, 1, 2, 7, 3, 8, 4, 5, 9, 6, 10, 11]⟩, 94⟩, #v[0, 1, 2, 4, 6, 7, 9, 3, 5, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 736], ⟨#v[0, 1, 2, 7, 8, 3, 4, 5, 9, 6, 10, 11]⟩, 94⟩, #v[0, 1, 2, 5, 6, 7, 9, 3, 4, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 792], ⟨#v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]⟩, 94⟩, #v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 808], ⟨#v[0, 1, 2, 3, 7, 4, 8, 9, 5, 6, 10, 11]⟩, 94⟩, #v[0, 1, 2, 3, 5, 8, 9, 4, 6, 7, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 816], ⟨#v[0, 1, 2, 7, 3, 4, 8, 9, 5, 6, 10, 11]⟩, 94⟩, #v[0, 1, 2, 4, 5, 8, 9, 3, 6, 7, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 840], ⟨#v[0, 1, 2, 3, 7, 8, 4, 9, 5, 6, 10, 11]⟩, 94⟩, #v[0, 1, 2, 3, 6, 8, 9, 4, 5, 7, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 848], ⟨#v[0, 1, 2, 7, 3, 8, 4, 9, 5, 6, 10, 11]⟩, 94⟩, #v[0, 1, 2, 4, 6, 8, 9, 3, 5, 7, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 864], ⟨#v[0, 1, 2, 7, 8, 3, 4, 9, 5, 6, 10, 11]⟩, 94⟩, #v[0, 1, 2, 5, 6, 8, 9, 3, 4, 7, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 904], ⟨#v[0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11]⟩, 94⟩, #v[0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[94]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 94) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 94) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 94) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 94) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 94) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexLeft modelLeaf02Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 94 := by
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

end Chunk0103

namespace Chunk0104

def targetRow : Rows := [1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 912], ⟨#v[0, 1, 2, 7, 3, 8, 9, 4, 5, 6, 10, 11]⟩, 94⟩, #v[0, 1, 2, 4, 7, 8, 9, 3, 5, 6, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 928], ⟨#v[0, 1, 2, 7, 8, 3, 9, 4, 5, 6, 10, 11]⟩, 94⟩, #v[0, 1, 2, 5, 7, 8, 9, 3, 4, 6, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 960], ⟨#v[0, 1, 2, 7, 8, 9, 3, 4, 5, 6, 10, 11]⟩, 94⟩, #v[0, 1, 2, 6, 7, 8, 9, 3, 4, 5, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 1016], ⟨#v[1, 2, 10, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 94⟩, #v[11, 0, 1, 3, 4, 5, 6, 7, 8, 9, 2, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[94]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 94) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 94) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 94) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 94) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 94) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexLeft modelLeaf02Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 94 := by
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

end Chunk0104

namespace Chunk0105

def targetRow : Rows := [1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 95⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 95⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 440], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 95⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 472], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 95⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 488], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 95⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 496], ⟨#v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11]⟩, 95⟩, #v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 95⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 696], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 95⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 728], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10, 11]⟩, 95⟩, #v[0, 1, 2, 3, 4, 6, 7, 9, 5, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 744], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 9, 7, 10, 11]⟩, 95⟩, #v[0, 1, 2, 3, 5, 6, 7, 9, 4, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 752], ⟨#v[0, 1, 2, 8, 3, 4, 5, 6, 9, 7, 10, 11]⟩, 95⟩, #v[0, 1, 2, 4, 5, 6, 7, 9, 3, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 824], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 95⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 856], ⟨#v[0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10, 11]⟩, 95⟩, #v[0, 1, 2, 3, 4, 6, 8, 9, 5, 7, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 872], ⟨#v[0, 1, 2, 3, 8, 4, 5, 9, 6, 7, 10, 11]⟩, 95⟩, #v[0, 1, 2, 3, 5, 6, 8, 9, 4, 7, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 880], ⟨#v[0, 1, 2, 8, 3, 4, 5, 9, 6, 7, 10, 11]⟩, 95⟩, #v[0, 1, 2, 4, 5, 6, 8, 9, 3, 7, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 920], ⟨#v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]⟩, 95⟩, #v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[95]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 95) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 95) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 95) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 95) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 95) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexLeft modelLeaf02Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 95 := by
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

end Chunk0105

namespace Chunk0106

def targetRow : Rows := [1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 936], ⟨#v[0, 1, 2, 3, 8, 4, 9, 5, 6, 7, 10, 11]⟩, 95⟩, #v[0, 1, 2, 3, 5, 7, 8, 9, 4, 6, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 944], ⟨#v[0, 1, 2, 8, 3, 4, 9, 5, 6, 7, 10, 11]⟩, 95⟩, #v[0, 1, 2, 4, 5, 7, 8, 9, 3, 6, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 968], ⟨#v[0, 1, 2, 3, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 95⟩, #v[0, 1, 2, 3, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 976], ⟨#v[0, 1, 2, 8, 3, 9, 4, 5, 6, 7, 10, 11]⟩, 95⟩, #v[0, 1, 2, 4, 6, 7, 8, 9, 3, 5, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 992], ⟨#v[0, 1, 2, 8, 9, 3, 4, 5, 6, 7, 10, 11]⟩, 95⟩, #v[0, 1, 2, 5, 6, 7, 8, 9, 3, 4, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 1016], ⟨#v[1, 2, 10, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 95⟩, #v[11, 0, 1, 3, 4, 5, 6, 7, 8, 9, 2, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[95]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 95) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 95) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 95) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 95) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 95) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexLeft modelLeaf02Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 95 := by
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

end Chunk0106

namespace Chunk0107

def targetRow : Rows := [1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 504]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 96⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 96⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 96⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 952], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 96⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 984], ⟨#v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]⟩, 96⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 1000], ⟨#v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11]⟩, 96⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]), (⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 1008], ⟨#v[0, 1, 2, 9, 3, 4, 5, 6, 7, 8, 10, 11]⟩, 96⟩, #v[0, 1, 2, 4, 5, 6, 7, 8, 9, 3, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 504, 1016], ⟨#v[1, 2, 10, 3, 4, 5, 6, 7, 8, 9, 11, 0]⟩, 96⟩, #v[11, 0, 1, 3, 4, 5, 6, 7, 8, 9, 2, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[96]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 96) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 96) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 96) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 96) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 96) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 32) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexLeft modelLeaf03Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 96 := by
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

end Chunk0107

namespace Chunk0108

def targetRow : Rows := [1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 1016]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 1016], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 97⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[97]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 97) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 97) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 97) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 97) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 97) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 33) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexLeft modelLeaf03Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 97 := by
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

end Chunk0108

namespace Chunk0109

def targetRow : Rows := [1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 98⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 98⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 98⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 98⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 98⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 8, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 98⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[98]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 98) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 98) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 98) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 98) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 98) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 34) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexLeft modelLeaf03Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 98 := by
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

end Chunk0109

namespace Chunk0110

def targetRow : Rows := [1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 99⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 99⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 99⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[99]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 99) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 99) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 99) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 99) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 99) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 35) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexLeft modelLeaf03Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 99 := by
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

end Chunk0110

namespace Chunk0111

def targetRow : Rows := [1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 100⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 1018], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 100⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 1017, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 100⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 1016], ⟨#v[1, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 100⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 1016], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 100⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[100]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 100) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 100) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 100) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 100) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 100) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 36) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexLeft modelLeaf03Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 100 := by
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

end Chunk0111

namespace Chunk0112

def targetRow : Rows := [1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 101⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[101]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 101) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 101) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 101) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 101) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 101) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 37) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexLeft modelLeaf03Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 101 := by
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

end Chunk0112

namespace Chunk0113

def targetRow : Rows := [1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 1276]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 1276], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 102⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 2300, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 102⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 0, 1272], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 102⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[102]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 102) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 102) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 102) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 102) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 102) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 38) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexLeft modelLeaf03Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 102 := by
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

end Chunk0113

namespace Chunk0114

def targetRow : Rows := [1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 103⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 103⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[103]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 103) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 103) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 103) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 103) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 103) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 39) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexLeft modelLeaf03Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 103 := by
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

end Chunk0114

namespace Chunk0115

def targetRow : Rows := [1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 104⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 104⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 104⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 104⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 104⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 104⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 104⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 104⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[104]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 104) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 104) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 104) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 104) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 104) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 40) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexLeft modelLeaf03Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 104 := by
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

end Chunk0115

namespace Chunk0116

def targetRow : Rows := [1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 105⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 105⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 105⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 105⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 105⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 105⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 105⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[105]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 105) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 105) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 105) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 105) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 105) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 41) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexLeft modelLeaf03Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 105 := by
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

end Chunk0116

namespace Chunk0117

def targetRow : Rows := [1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 106⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1018], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 106⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 1017, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 106⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 1017, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 106⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 1017, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 106⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 1017, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 106⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 1017, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 106⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1016], ⟨#v[1, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 106⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1016], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 106⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[106]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 106) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 106) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 106) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 106) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 106) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 42) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexLeft modelLeaf03Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 106 := by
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

end Chunk0117

namespace Chunk0118

def targetRow : Rows := [1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1032]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1032], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 107⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 2056, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 107⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[107]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 107) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 107) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 107) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 107) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 107) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 43) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexLeft modelLeaf03Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 107 := by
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

end Chunk0118

namespace Chunk0119

def targetRow : Rows := [1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1276]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1276], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 108⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 2300, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 108⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 2300, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 108⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 2300, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 108⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 2300, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 108⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 2300, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 108⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 1272], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 108⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[108]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 108) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 108) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 108) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexLeft modelSplit00_05Length (i := 108) (by decide)]
  unfold modelSplit00_05
  rw [modelIndexRight modelSplit00_02Length (i := 108) (by decide)]
  unfold modelSplit02_05
  rw [modelIndexRight modelLeaf02Length (i := 44) (by decide)]
  unfold modelSplit03_05
  rw [modelIndexLeft modelLeaf03Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 108 := by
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

end Chunk0119

#print axioms Chunk0096.target_located
#print axioms Chunk0096.route_verified
#print axioms Chunk0097.target_located
#print axioms Chunk0097.route_verified
#print axioms Chunk0098.target_located
#print axioms Chunk0098.route_verified
#print axioms Chunk0099.target_located
#print axioms Chunk0099.route_verified
#print axioms Chunk0100.target_located
#print axioms Chunk0100.route_verified
#print axioms Chunk0101.target_located
#print axioms Chunk0101.route_verified
#print axioms Chunk0102.target_located
#print axioms Chunk0102.route_verified
#print axioms Chunk0103.target_located
#print axioms Chunk0103.route_verified
#print axioms Chunk0104.target_located
#print axioms Chunk0104.route_verified
#print axioms Chunk0105.target_located
#print axioms Chunk0105.route_verified
#print axioms Chunk0106.target_located
#print axioms Chunk0106.route_verified
#print axioms Chunk0107.target_located
#print axioms Chunk0107.route_verified
#print axioms Chunk0108.target_located
#print axioms Chunk0108.route_verified
#print axioms Chunk0109.target_located
#print axioms Chunk0109.route_verified
#print axioms Chunk0110.target_located
#print axioms Chunk0110.route_verified
#print axioms Chunk0111.target_located
#print axioms Chunk0111.route_verified
#print axioms Chunk0112.target_located
#print axioms Chunk0112.route_verified
#print axioms Chunk0113.target_located
#print axioms Chunk0113.route_verified
#print axioms Chunk0114.target_located
#print axioms Chunk0114.route_verified
#print axioms Chunk0115.target_located
#print axioms Chunk0115.route_verified
#print axioms Chunk0116.target_located
#print axioms Chunk0116.route_verified
#print axioms Chunk0117.target_located
#print axioms Chunk0117.route_verified
#print axioms Chunk0118.target_located
#print axioms Chunk0118.route_verified
#print axioms Chunk0119.target_located
#print axioms Chunk0119.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
