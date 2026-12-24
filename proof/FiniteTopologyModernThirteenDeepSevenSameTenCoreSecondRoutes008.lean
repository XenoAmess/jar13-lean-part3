module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0192

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 72], ⟨#v[2, 0, 1, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 171⟩, #v[1, 2, 0, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 136], ⟨#v[2, 0, 1, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 171⟩, #v[1, 2, 0, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 264], ⟨#v[2, 0, 1, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 171⟩, #v[1, 2, 0, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 520], ⟨#v[2, 0, 1, 3, 5, 6, 7, 8, 9, 4, 11, 10]⟩, 171⟩, #v[1, 2, 0, 3, 9, 4, 5, 6, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[171]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 171) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 171) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 171) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 171) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 11) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 171 := by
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

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 172⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 172⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 128], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 172⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 256], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 172⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 512], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 172⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 172⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 80], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 172⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 96], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 172⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 144], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 172⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 160], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 172⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 192], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 172⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 272], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 172⟩, #v[0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 288], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 172⟩, #v[0, 1, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 320], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 172⟩, #v[0, 1, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 384], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 172⟩, #v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 528], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 9, 4, 11, 10]⟩, 172⟩, #v[0, 1, 2, 4, 9, 3, 5, 6, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[172]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 172) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 172) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 172) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 172) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 12) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 172 := by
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

end Chunk0193

namespace Chunk0194

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 544], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 9, 4, 11, 10]⟩, 172⟩, #v[0, 1, 2, 5, 9, 3, 4, 6, 7, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 576], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 9, 4, 11, 10]⟩, 172⟩, #v[0, 1, 2, 6, 9, 3, 4, 5, 7, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 640], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 9, 4, 11, 10]⟩, 172⟩, #v[0, 1, 2, 7, 9, 3, 4, 5, 6, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 768], ⟨#v[0, 1, 2, 5, 6, 7, 8, 9, 3, 4, 11, 10]⟩, 172⟩, #v[0, 1, 2, 8, 9, 3, 4, 5, 6, 7, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 48], ⟨#v[0, 2, 1, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 172⟩, #v[0, 2, 1, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 80], ⟨#v[0, 2, 1, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 172⟩, #v[0, 2, 1, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 96], ⟨#v[0, 2, 1, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 172⟩, #v[0, 2, 1, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 144], ⟨#v[0, 2, 1, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 172⟩, #v[0, 2, 1, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 160], ⟨#v[0, 2, 1, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 172⟩, #v[0, 2, 1, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 192], ⟨#v[0, 2, 1, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 172⟩, #v[0, 2, 1, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 272], ⟨#v[0, 2, 1, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 172⟩, #v[0, 2, 1, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 288], ⟨#v[0, 2, 1, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 172⟩, #v[0, 2, 1, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 320], ⟨#v[0, 2, 1, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 172⟩, #v[0, 2, 1, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 384], ⟨#v[0, 2, 1, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 172⟩, #v[0, 2, 1, 7, 8, 3, 4, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 528], ⟨#v[0, 2, 1, 5, 3, 6, 7, 8, 9, 4, 11, 10]⟩, 172⟩, #v[0, 2, 1, 4, 9, 3, 5, 6, 7, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 544], ⟨#v[0, 2, 1, 5, 6, 3, 7, 8, 9, 4, 11, 10]⟩, 172⟩, #v[0, 2, 1, 5, 9, 3, 4, 6, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[172]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 172) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 172) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 172) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 172) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 12) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 172 := by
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

end Chunk0194

namespace Chunk0195

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 576], ⟨#v[0, 2, 1, 5, 6, 7, 3, 8, 9, 4, 11, 10]⟩, 172⟩, #v[0, 2, 1, 6, 9, 3, 4, 5, 7, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 640], ⟨#v[0, 2, 1, 5, 6, 7, 8, 3, 9, 4, 11, 10]⟩, 172⟩, #v[0, 2, 1, 7, 9, 3, 4, 5, 6, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 768], ⟨#v[0, 2, 1, 5, 6, 7, 8, 9, 3, 4, 11, 10]⟩, 172⟩, #v[0, 2, 1, 8, 9, 3, 4, 5, 6, 7, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 48], ⟨#v[2, 0, 1, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 172⟩, #v[1, 2, 0, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 80], ⟨#v[2, 0, 1, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 172⟩, #v[1, 2, 0, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 96], ⟨#v[2, 0, 1, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 172⟩, #v[1, 2, 0, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 144], ⟨#v[2, 0, 1, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 172⟩, #v[1, 2, 0, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 160], ⟨#v[2, 0, 1, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 172⟩, #v[1, 2, 0, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 192], ⟨#v[2, 0, 1, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 172⟩, #v[1, 2, 0, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 272], ⟨#v[2, 0, 1, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 172⟩, #v[1, 2, 0, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 288], ⟨#v[2, 0, 1, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 172⟩, #v[1, 2, 0, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 320], ⟨#v[2, 0, 1, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 172⟩, #v[1, 2, 0, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 384], ⟨#v[2, 0, 1, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 172⟩, #v[1, 2, 0, 7, 8, 3, 4, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 528], ⟨#v[2, 0, 1, 5, 3, 6, 7, 8, 9, 4, 11, 10]⟩, 172⟩, #v[1, 2, 0, 4, 9, 3, 5, 6, 7, 8, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 544], ⟨#v[2, 0, 1, 5, 6, 3, 7, 8, 9, 4, 11, 10]⟩, 172⟩, #v[1, 2, 0, 5, 9, 3, 4, 6, 7, 8, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 576], ⟨#v[2, 0, 1, 5, 6, 7, 3, 8, 9, 4, 11, 10]⟩, 172⟩, #v[1, 2, 0, 6, 9, 3, 4, 5, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[172]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 172) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 172) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 172) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 172) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 12) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 172 := by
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

end Chunk0195

namespace Chunk0196

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 640], ⟨#v[2, 0, 1, 5, 6, 7, 8, 3, 9, 4, 11, 10]⟩, 172⟩, #v[1, 2, 0, 7, 9, 3, 4, 5, 6, 8, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 768], ⟨#v[2, 0, 1, 5, 6, 7, 8, 9, 3, 4, 11, 10]⟩, 172⟩, #v[1, 2, 0, 8, 9, 3, 4, 5, 6, 7, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[172]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 172) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 172) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 172) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 172) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 12) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 172 := by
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

end Chunk0196

namespace Chunk0197

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 173⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 1018], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 173⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 173⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 173⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 173⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 173⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 80], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 173⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 96], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 173⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 173⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 144], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 173⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 160], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 173⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 192], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 173⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 264], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 173⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 272], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 173⟩, #v[0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 288], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 173⟩, #v[0, 1, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 320], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 173⟩, #v[0, 1, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[173]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 173) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 173) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 173) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 173) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 13) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 173 := by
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

end Chunk0197

namespace Chunk0198

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 384], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 173⟩, #v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 520], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 11, 10]⟩, 173⟩, #v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 528], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 9, 4, 11, 10]⟩, 173⟩, #v[0, 1, 2, 4, 9, 3, 5, 6, 7, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 544], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 9, 4, 11, 10]⟩, 173⟩, #v[0, 1, 2, 5, 9, 3, 4, 6, 7, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 576], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 9, 4, 11, 10]⟩, 173⟩, #v[0, 1, 2, 6, 9, 3, 4, 5, 7, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 640], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 9, 4, 11, 10]⟩, 173⟩, #v[0, 1, 2, 7, 9, 3, 4, 5, 6, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 768], ⟨#v[0, 1, 2, 5, 6, 7, 8, 9, 3, 4, 11, 10]⟩, 173⟩, #v[0, 1, 2, 8, 9, 3, 4, 5, 6, 7, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 24], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 173⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 40], ⟨#v[0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 173⟩, #v[0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 48], ⟨#v[0, 2, 1, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 173⟩, #v[0, 2, 1, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 72], ⟨#v[0, 2, 1, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 173⟩, #v[0, 2, 1, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 80], ⟨#v[0, 2, 1, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 173⟩, #v[0, 2, 1, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 96], ⟨#v[0, 2, 1, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 173⟩, #v[0, 2, 1, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 136], ⟨#v[0, 2, 1, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 173⟩, #v[0, 2, 1, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 144], ⟨#v[0, 2, 1, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 173⟩, #v[0, 2, 1, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 160], ⟨#v[0, 2, 1, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 173⟩, #v[0, 2, 1, 5, 7, 3, 4, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[173]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 173) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 173) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 173) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 173) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 13) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 173 := by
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

end Chunk0198

namespace Chunk0199

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 192], ⟨#v[0, 2, 1, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 173⟩, #v[0, 2, 1, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 264], ⟨#v[0, 2, 1, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 173⟩, #v[0, 2, 1, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 272], ⟨#v[0, 2, 1, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 173⟩, #v[0, 2, 1, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 288], ⟨#v[0, 2, 1, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 173⟩, #v[0, 2, 1, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 320], ⟨#v[0, 2, 1, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 173⟩, #v[0, 2, 1, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 384], ⟨#v[0, 2, 1, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 173⟩, #v[0, 2, 1, 7, 8, 3, 4, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 520], ⟨#v[0, 2, 1, 3, 5, 6, 7, 8, 9, 4, 11, 10]⟩, 173⟩, #v[0, 2, 1, 3, 9, 4, 5, 6, 7, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 528], ⟨#v[0, 2, 1, 5, 3, 6, 7, 8, 9, 4, 11, 10]⟩, 173⟩, #v[0, 2, 1, 4, 9, 3, 5, 6, 7, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 544], ⟨#v[0, 2, 1, 5, 6, 3, 7, 8, 9, 4, 11, 10]⟩, 173⟩, #v[0, 2, 1, 5, 9, 3, 4, 6, 7, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 576], ⟨#v[0, 2, 1, 5, 6, 7, 3, 8, 9, 4, 11, 10]⟩, 173⟩, #v[0, 2, 1, 6, 9, 3, 4, 5, 7, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 640], ⟨#v[0, 2, 1, 5, 6, 7, 8, 3, 9, 4, 11, 10]⟩, 173⟩, #v[0, 2, 1, 7, 9, 3, 4, 5, 6, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 768], ⟨#v[0, 2, 1, 5, 6, 7, 8, 9, 3, 4, 11, 10]⟩, 173⟩, #v[0, 2, 1, 8, 9, 3, 4, 5, 6, 7, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 1016], ⟨#v[1, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 173⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 1016], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 173⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[173]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 173) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 173) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 173) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 173) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 13) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 173 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 1048]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 1048], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 174⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[174]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 174) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 174) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 174) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 174) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 14) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 174 := by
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

end Chunk0200

namespace Chunk0201

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 2044]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 2044], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 175⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 2040], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 175⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 24], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 175⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 40], ⟨#v[2, 0, 1, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 175⟩, #v[1, 2, 0, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 48], ⟨#v[2, 0, 1, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 175⟩, #v[1, 2, 0, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 72], ⟨#v[2, 0, 1, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 175⟩, #v[1, 2, 0, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 80], ⟨#v[2, 0, 1, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 175⟩, #v[1, 2, 0, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 96], ⟨#v[2, 0, 1, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 175⟩, #v[1, 2, 0, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 136], ⟨#v[2, 0, 1, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 175⟩, #v[1, 2, 0, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 144], ⟨#v[2, 0, 1, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 175⟩, #v[1, 2, 0, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 160], ⟨#v[2, 0, 1, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 175⟩, #v[1, 2, 0, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 192], ⟨#v[2, 0, 1, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 175⟩, #v[1, 2, 0, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 264], ⟨#v[2, 0, 1, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 175⟩, #v[1, 2, 0, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 272], ⟨#v[2, 0, 1, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 175⟩, #v[1, 2, 0, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 288], ⟨#v[2, 0, 1, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 175⟩, #v[1, 2, 0, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 320], ⟨#v[2, 0, 1, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 175⟩, #v[1, 2, 0, 6, 8, 3, 4, 5, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[175]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 175) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 175) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 175) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 175) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 15) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 175 := by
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

end Chunk0201

namespace Chunk0202

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 2044]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 384], ⟨#v[2, 0, 1, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 175⟩, #v[1, 2, 0, 7, 8, 3, 4, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 520], ⟨#v[2, 0, 1, 3, 5, 6, 7, 8, 9, 4, 11, 10]⟩, 175⟩, #v[1, 2, 0, 3, 9, 4, 5, 6, 7, 8, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 528], ⟨#v[2, 0, 1, 5, 3, 6, 7, 8, 9, 4, 11, 10]⟩, 175⟩, #v[1, 2, 0, 4, 9, 3, 5, 6, 7, 8, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 544], ⟨#v[2, 0, 1, 5, 6, 3, 7, 8, 9, 4, 11, 10]⟩, 175⟩, #v[1, 2, 0, 5, 9, 3, 4, 6, 7, 8, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 576], ⟨#v[2, 0, 1, 5, 6, 7, 3, 8, 9, 4, 11, 10]⟩, 175⟩, #v[1, 2, 0, 6, 9, 3, 4, 5, 7, 8, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 640], ⟨#v[2, 0, 1, 5, 6, 7, 8, 3, 9, 4, 11, 10]⟩, 175⟩, #v[1, 2, 0, 7, 9, 3, 4, 5, 6, 8, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 768], ⟨#v[2, 0, 1, 5, 6, 7, 8, 9, 3, 4, 11, 10]⟩, 175⟩, #v[1, 2, 0, 8, 9, 3, 4, 5, 6, 7, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[175]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 175) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 175) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 175) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 175) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 15) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 175 := by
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

end Chunk0202

namespace Chunk0203

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 176⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 176⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 176⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 176⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 176⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 176⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 176⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 176⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 176⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 280], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 176⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 296], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 176⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 328], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 176⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 392], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 176⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 536], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 11, 10]⟩, 176⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 552], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 9, 5, 11, 10]⟩, 176⟩, #v[0, 1, 2, 3, 5, 9, 4, 6, 7, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 584], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 9, 5, 11, 10]⟩, 176⟩, #v[0, 1, 2, 3, 6, 9, 4, 5, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[176]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 176) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 176) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 176) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 176) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 16) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 176 := by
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

end Chunk0203

namespace Chunk0204

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 648], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 9, 5, 11, 10]⟩, 176⟩, #v[0, 1, 2, 3, 7, 9, 4, 5, 6, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 776], ⟨#v[0, 1, 2, 3, 6, 7, 8, 9, 4, 5, 11, 10]⟩, 176⟩, #v[0, 1, 2, 3, 8, 9, 4, 5, 6, 7, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 56], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 176⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 88], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 176⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 104], ⟨#v[0, 2, 1, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 176⟩, #v[0, 2, 1, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 152], ⟨#v[0, 2, 1, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 176⟩, #v[0, 2, 1, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 168], ⟨#v[0, 2, 1, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 176⟩, #v[0, 2, 1, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 200], ⟨#v[0, 2, 1, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 176⟩, #v[0, 2, 1, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 280], ⟨#v[0, 2, 1, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 176⟩, #v[0, 2, 1, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 296], ⟨#v[0, 2, 1, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 176⟩, #v[0, 2, 1, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 328], ⟨#v[0, 2, 1, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 176⟩, #v[0, 2, 1, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 392], ⟨#v[0, 2, 1, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 176⟩, #v[0, 2, 1, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 536], ⟨#v[0, 2, 1, 3, 4, 6, 7, 8, 9, 5, 11, 10]⟩, 176⟩, #v[0, 2, 1, 3, 4, 9, 5, 6, 7, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 552], ⟨#v[0, 2, 1, 3, 6, 4, 7, 8, 9, 5, 11, 10]⟩, 176⟩, #v[0, 2, 1, 3, 5, 9, 4, 6, 7, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 584], ⟨#v[0, 2, 1, 3, 6, 7, 4, 8, 9, 5, 11, 10]⟩, 176⟩, #v[0, 2, 1, 3, 6, 9, 4, 5, 7, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 648], ⟨#v[0, 2, 1, 3, 6, 7, 8, 4, 9, 5, 11, 10]⟩, 176⟩, #v[0, 2, 1, 3, 7, 9, 4, 5, 6, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[176]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 176) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 176) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 176) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 176) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 16) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 176 := by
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

end Chunk0204

namespace Chunk0205

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 776], ⟨#v[0, 2, 1, 3, 6, 7, 8, 9, 4, 5, 11, 10]⟩, 176⟩, #v[0, 2, 1, 3, 8, 9, 4, 5, 6, 7, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 56], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 176⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 88], ⟨#v[2, 0, 1, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 176⟩, #v[1, 2, 0, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 104], ⟨#v[2, 0, 1, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 176⟩, #v[1, 2, 0, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 152], ⟨#v[2, 0, 1, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 176⟩, #v[1, 2, 0, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 168], ⟨#v[2, 0, 1, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 176⟩, #v[1, 2, 0, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 200], ⟨#v[2, 0, 1, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 176⟩, #v[1, 2, 0, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 280], ⟨#v[2, 0, 1, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 176⟩, #v[1, 2, 0, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 296], ⟨#v[2, 0, 1, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 176⟩, #v[1, 2, 0, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 328], ⟨#v[2, 0, 1, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 176⟩, #v[1, 2, 0, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 392], ⟨#v[2, 0, 1, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 176⟩, #v[1, 2, 0, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 536], ⟨#v[2, 0, 1, 3, 4, 6, 7, 8, 9, 5, 11, 10]⟩, 176⟩, #v[1, 2, 0, 3, 4, 9, 5, 6, 7, 8, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 552], ⟨#v[2, 0, 1, 3, 6, 4, 7, 8, 9, 5, 11, 10]⟩, 176⟩, #v[1, 2, 0, 3, 5, 9, 4, 6, 7, 8, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 584], ⟨#v[2, 0, 1, 3, 6, 7, 4, 8, 9, 5, 11, 10]⟩, 176⟩, #v[1, 2, 0, 3, 6, 9, 4, 5, 7, 8, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 648], ⟨#v[2, 0, 1, 3, 6, 7, 8, 4, 9, 5, 11, 10]⟩, 176⟩, #v[1, 2, 0, 3, 7, 9, 4, 5, 6, 8, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 776], ⟨#v[2, 0, 1, 3, 6, 7, 8, 9, 4, 5, 11, 10]⟩, 176⟩, #v[1, 2, 0, 3, 8, 9, 4, 5, 6, 7, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[176]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 176) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 176) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 176) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 176) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 16) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 176 := by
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

end Chunk0205

namespace Chunk0206

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 177⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 177⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 256], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 177⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 512], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 177⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 177⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 177⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 177⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 177⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 304], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 177⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 336], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 177⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 352], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 177⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 400], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 177⟩, #v[0, 1, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 416], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 177⟩, #v[0, 1, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 448], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 177⟩, #v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 560], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 9, 5, 11, 10]⟩, 177⟩, #v[0, 1, 2, 4, 5, 9, 3, 6, 7, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 592], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 9, 5, 11, 10]⟩, 177⟩, #v[0, 1, 2, 4, 6, 9, 3, 5, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[177]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 177) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 177) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 177) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 177) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 17) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 177 := by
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

end Chunk0206

namespace Chunk0207

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 608], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 9, 5, 11, 10]⟩, 177⟩, #v[0, 1, 2, 5, 6, 9, 3, 4, 7, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 656], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 9, 5, 11, 10]⟩, 177⟩, #v[0, 1, 2, 4, 7, 9, 3, 5, 6, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 672], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 9, 5, 11, 10]⟩, 177⟩, #v[0, 1, 2, 5, 7, 9, 3, 4, 6, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 704], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 9, 5, 11, 10]⟩, 177⟩, #v[0, 1, 2, 6, 7, 9, 3, 4, 5, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 784], ⟨#v[0, 1, 2, 6, 3, 7, 8, 9, 4, 5, 11, 10]⟩, 177⟩, #v[0, 1, 2, 4, 8, 9, 3, 5, 6, 7, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 800], ⟨#v[0, 1, 2, 6, 7, 3, 8, 9, 4, 5, 11, 10]⟩, 177⟩, #v[0, 1, 2, 5, 8, 9, 3, 4, 6, 7, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 832], ⟨#v[0, 1, 2, 6, 7, 8, 3, 9, 4, 5, 11, 10]⟩, 177⟩, #v[0, 1, 2, 6, 8, 9, 3, 4, 5, 7, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 896], ⟨#v[0, 1, 2, 6, 7, 8, 9, 3, 4, 5, 11, 10]⟩, 177⟩, #v[0, 1, 2, 7, 8, 9, 3, 4, 5, 6, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 112], ⟨#v[0, 2, 1, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 177⟩, #v[0, 2, 1, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 176], ⟨#v[0, 2, 1, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 177⟩, #v[0, 2, 1, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 208], ⟨#v[0, 2, 1, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 177⟩, #v[0, 2, 1, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 224], ⟨#v[0, 2, 1, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 177⟩, #v[0, 2, 1, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 304], ⟨#v[0, 2, 1, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 177⟩, #v[0, 2, 1, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 336], ⟨#v[0, 2, 1, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 177⟩, #v[0, 2, 1, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 352], ⟨#v[0, 2, 1, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 177⟩, #v[0, 2, 1, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 400], ⟨#v[0, 2, 1, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 177⟩, #v[0, 2, 1, 4, 7, 8, 3, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[177]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 177) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 177) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 177) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 177) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 17) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 177 := by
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

end Chunk0207

namespace Chunk0208

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 416], ⟨#v[0, 2, 1, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 177⟩, #v[0, 2, 1, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 448], ⟨#v[0, 2, 1, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 177⟩, #v[0, 2, 1, 6, 7, 8, 3, 4, 5, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 560], ⟨#v[0, 2, 1, 6, 3, 4, 7, 8, 9, 5, 11, 10]⟩, 177⟩, #v[0, 2, 1, 4, 5, 9, 3, 6, 7, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 592], ⟨#v[0, 2, 1, 6, 3, 7, 4, 8, 9, 5, 11, 10]⟩, 177⟩, #v[0, 2, 1, 4, 6, 9, 3, 5, 7, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 608], ⟨#v[0, 2, 1, 6, 7, 3, 4, 8, 9, 5, 11, 10]⟩, 177⟩, #v[0, 2, 1, 5, 6, 9, 3, 4, 7, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 656], ⟨#v[0, 2, 1, 6, 3, 7, 8, 4, 9, 5, 11, 10]⟩, 177⟩, #v[0, 2, 1, 4, 7, 9, 3, 5, 6, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 672], ⟨#v[0, 2, 1, 6, 7, 3, 8, 4, 9, 5, 11, 10]⟩, 177⟩, #v[0, 2, 1, 5, 7, 9, 3, 4, 6, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 704], ⟨#v[0, 2, 1, 6, 7, 8, 3, 4, 9, 5, 11, 10]⟩, 177⟩, #v[0, 2, 1, 6, 7, 9, 3, 4, 5, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 784], ⟨#v[0, 2, 1, 6, 3, 7, 8, 9, 4, 5, 11, 10]⟩, 177⟩, #v[0, 2, 1, 4, 8, 9, 3, 5, 6, 7, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 800], ⟨#v[0, 2, 1, 6, 7, 3, 8, 9, 4, 5, 11, 10]⟩, 177⟩, #v[0, 2, 1, 5, 8, 9, 3, 4, 6, 7, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 832], ⟨#v[0, 2, 1, 6, 7, 8, 3, 9, 4, 5, 11, 10]⟩, 177⟩, #v[0, 2, 1, 6, 8, 9, 3, 4, 5, 7, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 896], ⟨#v[0, 2, 1, 6, 7, 8, 9, 3, 4, 5, 11, 10]⟩, 177⟩, #v[0, 2, 1, 7, 8, 9, 3, 4, 5, 6, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 112], ⟨#v[2, 0, 1, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 177⟩, #v[1, 2, 0, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 176], ⟨#v[2, 0, 1, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 177⟩, #v[1, 2, 0, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 208], ⟨#v[2, 0, 1, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 177⟩, #v[1, 2, 0, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 224], ⟨#v[2, 0, 1, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 177⟩, #v[1, 2, 0, 5, 6, 7, 3, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[177]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 177) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 177) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 177) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 177) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 17) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 177 := by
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

end Chunk0208

namespace Chunk0209

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 304], ⟨#v[2, 0, 1, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 177⟩, #v[1, 2, 0, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 336], ⟨#v[2, 0, 1, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 177⟩, #v[1, 2, 0, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 352], ⟨#v[2, 0, 1, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 177⟩, #v[1, 2, 0, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 400], ⟨#v[2, 0, 1, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 177⟩, #v[1, 2, 0, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 416], ⟨#v[2, 0, 1, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 177⟩, #v[1, 2, 0, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 448], ⟨#v[2, 0, 1, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 177⟩, #v[1, 2, 0, 6, 7, 8, 3, 4, 5, 9, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 560], ⟨#v[2, 0, 1, 6, 3, 4, 7, 8, 9, 5, 11, 10]⟩, 177⟩, #v[1, 2, 0, 4, 5, 9, 3, 6, 7, 8, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 592], ⟨#v[2, 0, 1, 6, 3, 7, 4, 8, 9, 5, 11, 10]⟩, 177⟩, #v[1, 2, 0, 4, 6, 9, 3, 5, 7, 8, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 608], ⟨#v[2, 0, 1, 6, 7, 3, 4, 8, 9, 5, 11, 10]⟩, 177⟩, #v[1, 2, 0, 5, 6, 9, 3, 4, 7, 8, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 656], ⟨#v[2, 0, 1, 6, 3, 7, 8, 4, 9, 5, 11, 10]⟩, 177⟩, #v[1, 2, 0, 4, 7, 9, 3, 5, 6, 8, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 672], ⟨#v[2, 0, 1, 6, 7, 3, 8, 4, 9, 5, 11, 10]⟩, 177⟩, #v[1, 2, 0, 5, 7, 9, 3, 4, 6, 8, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 704], ⟨#v[2, 0, 1, 6, 7, 8, 3, 4, 9, 5, 11, 10]⟩, 177⟩, #v[1, 2, 0, 6, 7, 9, 3, 4, 5, 8, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 784], ⟨#v[2, 0, 1, 6, 3, 7, 8, 9, 4, 5, 11, 10]⟩, 177⟩, #v[1, 2, 0, 4, 8, 9, 3, 5, 6, 7, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 800], ⟨#v[2, 0, 1, 6, 7, 3, 8, 9, 4, 5, 11, 10]⟩, 177⟩, #v[1, 2, 0, 5, 8, 9, 3, 4, 6, 7, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 832], ⟨#v[2, 0, 1, 6, 7, 8, 3, 9, 4, 5, 11, 10]⟩, 177⟩, #v[1, 2, 0, 6, 8, 9, 3, 4, 5, 7, 11, 10]), (⟨[3064, 1016, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 896], ⟨#v[2, 0, 1, 6, 7, 8, 9, 3, 4, 5, 11, 10]⟩, 177⟩, #v[1, 2, 0, 7, 8, 9, 3, 4, 5, 6, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[177]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 177) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 177) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 177) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 177) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 17) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 177 := by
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

end Chunk0209

namespace Chunk0210

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 178⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 1018], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 178⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 178⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 178⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 178⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 178⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 178⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 178⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 178⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 178⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 178⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 178⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 280], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 178⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 296], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 178⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 304], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 178⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 328], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 178⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[178]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 178) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 178) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 178) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 178) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 18) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 178 := by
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

end Chunk0210

namespace Chunk0211

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 336], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 178⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 352], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 178⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 392], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 178⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 400], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 178⟩, #v[0, 1, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 416], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 178⟩, #v[0, 1, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 448], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 178⟩, #v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 536], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 11, 10]⟩, 178⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 552], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 9, 5, 11, 10]⟩, 178⟩, #v[0, 1, 2, 3, 5, 9, 4, 6, 7, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 560], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 9, 5, 11, 10]⟩, 178⟩, #v[0, 1, 2, 4, 5, 9, 3, 6, 7, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 584], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 9, 5, 11, 10]⟩, 178⟩, #v[0, 1, 2, 3, 6, 9, 4, 5, 7, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 592], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 9, 5, 11, 10]⟩, 178⟩, #v[0, 1, 2, 4, 6, 9, 3, 5, 7, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 608], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 9, 5, 11, 10]⟩, 178⟩, #v[0, 1, 2, 5, 6, 9, 3, 4, 7, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 648], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 9, 5, 11, 10]⟩, 178⟩, #v[0, 1, 2, 3, 7, 9, 4, 5, 6, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 656], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 9, 5, 11, 10]⟩, 178⟩, #v[0, 1, 2, 4, 7, 9, 3, 5, 6, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 672], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 9, 5, 11, 10]⟩, 178⟩, #v[0, 1, 2, 5, 7, 9, 3, 4, 6, 8, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 704], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 9, 5, 11, 10]⟩, 178⟩, #v[0, 1, 2, 6, 7, 9, 3, 4, 5, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[178]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 178) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 178) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 178) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 178) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 18) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 178 := by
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

end Chunk0211

namespace Chunk0212

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 776], ⟨#v[0, 1, 2, 3, 6, 7, 8, 9, 4, 5, 11, 10]⟩, 178⟩, #v[0, 1, 2, 3, 8, 9, 4, 5, 6, 7, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 784], ⟨#v[0, 1, 2, 6, 3, 7, 8, 9, 4, 5, 11, 10]⟩, 178⟩, #v[0, 1, 2, 4, 8, 9, 3, 5, 6, 7, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 800], ⟨#v[0, 1, 2, 6, 7, 3, 8, 9, 4, 5, 11, 10]⟩, 178⟩, #v[0, 1, 2, 5, 8, 9, 3, 4, 6, 7, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 832], ⟨#v[0, 1, 2, 6, 7, 8, 3, 9, 4, 5, 11, 10]⟩, 178⟩, #v[0, 1, 2, 6, 8, 9, 3, 4, 5, 7, 11, 10]), (⟨[1016, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 896], ⟨#v[0, 1, 2, 6, 7, 8, 9, 3, 4, 5, 11, 10]⟩, 178⟩, #v[0, 1, 2, 7, 8, 9, 3, 4, 5, 6, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 56], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 178⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 88], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 178⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 104], ⟨#v[0, 2, 1, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 178⟩, #v[0, 2, 1, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 112], ⟨#v[0, 2, 1, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 178⟩, #v[0, 2, 1, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 152], ⟨#v[0, 2, 1, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 178⟩, #v[0, 2, 1, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 168], ⟨#v[0, 2, 1, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 178⟩, #v[0, 2, 1, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 176], ⟨#v[0, 2, 1, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 178⟩, #v[0, 2, 1, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 200], ⟨#v[0, 2, 1, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 178⟩, #v[0, 2, 1, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 208], ⟨#v[0, 2, 1, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 178⟩, #v[0, 2, 1, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 224], ⟨#v[0, 2, 1, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 178⟩, #v[0, 2, 1, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 280], ⟨#v[0, 2, 1, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 178⟩, #v[0, 2, 1, 3, 4, 8, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[178]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 178) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 178) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 178) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 178) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 18) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 178 := by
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

end Chunk0212

namespace Chunk0213

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 296], ⟨#v[0, 2, 1, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 178⟩, #v[0, 2, 1, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 304], ⟨#v[0, 2, 1, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 178⟩, #v[0, 2, 1, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 328], ⟨#v[0, 2, 1, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 178⟩, #v[0, 2, 1, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 336], ⟨#v[0, 2, 1, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 178⟩, #v[0, 2, 1, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 352], ⟨#v[0, 2, 1, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 178⟩, #v[0, 2, 1, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 392], ⟨#v[0, 2, 1, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 178⟩, #v[0, 2, 1, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 400], ⟨#v[0, 2, 1, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 178⟩, #v[0, 2, 1, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 416], ⟨#v[0, 2, 1, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 178⟩, #v[0, 2, 1, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 448], ⟨#v[0, 2, 1, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 178⟩, #v[0, 2, 1, 6, 7, 8, 3, 4, 5, 9, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 536], ⟨#v[0, 2, 1, 3, 4, 6, 7, 8, 9, 5, 11, 10]⟩, 178⟩, #v[0, 2, 1, 3, 4, 9, 5, 6, 7, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 552], ⟨#v[0, 2, 1, 3, 6, 4, 7, 8, 9, 5, 11, 10]⟩, 178⟩, #v[0, 2, 1, 3, 5, 9, 4, 6, 7, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 560], ⟨#v[0, 2, 1, 6, 3, 4, 7, 8, 9, 5, 11, 10]⟩, 178⟩, #v[0, 2, 1, 4, 5, 9, 3, 6, 7, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 584], ⟨#v[0, 2, 1, 3, 6, 7, 4, 8, 9, 5, 11, 10]⟩, 178⟩, #v[0, 2, 1, 3, 6, 9, 4, 5, 7, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 592], ⟨#v[0, 2, 1, 6, 3, 7, 4, 8, 9, 5, 11, 10]⟩, 178⟩, #v[0, 2, 1, 4, 6, 9, 3, 5, 7, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 608], ⟨#v[0, 2, 1, 6, 7, 3, 4, 8, 9, 5, 11, 10]⟩, 178⟩, #v[0, 2, 1, 5, 6, 9, 3, 4, 7, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 648], ⟨#v[0, 2, 1, 3, 6, 7, 8, 4, 9, 5, 11, 10]⟩, 178⟩, #v[0, 2, 1, 3, 7, 9, 4, 5, 6, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[178]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 178) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 178) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 178) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 178) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 18) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 178 := by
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

end Chunk0213

namespace Chunk0214

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 656], ⟨#v[0, 2, 1, 6, 3, 7, 8, 4, 9, 5, 11, 10]⟩, 178⟩, #v[0, 2, 1, 4, 7, 9, 3, 5, 6, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 672], ⟨#v[0, 2, 1, 6, 7, 3, 8, 4, 9, 5, 11, 10]⟩, 178⟩, #v[0, 2, 1, 5, 7, 9, 3, 4, 6, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 704], ⟨#v[0, 2, 1, 6, 7, 8, 3, 4, 9, 5, 11, 10]⟩, 178⟩, #v[0, 2, 1, 6, 7, 9, 3, 4, 5, 8, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 776], ⟨#v[0, 2, 1, 3, 6, 7, 8, 9, 4, 5, 11, 10]⟩, 178⟩, #v[0, 2, 1, 3, 8, 9, 4, 5, 6, 7, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 784], ⟨#v[0, 2, 1, 6, 3, 7, 8, 9, 4, 5, 11, 10]⟩, 178⟩, #v[0, 2, 1, 4, 8, 9, 3, 5, 6, 7, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 800], ⟨#v[0, 2, 1, 6, 7, 3, 8, 9, 4, 5, 11, 10]⟩, 178⟩, #v[0, 2, 1, 5, 8, 9, 3, 4, 6, 7, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 832], ⟨#v[0, 2, 1, 6, 7, 8, 3, 9, 4, 5, 11, 10]⟩, 178⟩, #v[0, 2, 1, 6, 8, 9, 3, 4, 5, 7, 11, 10]), (⟨[1016, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 1017, 896], ⟨#v[0, 2, 1, 6, 7, 8, 9, 3, 4, 5, 11, 10]⟩, 178⟩, #v[0, 2, 1, 7, 8, 9, 3, 4, 5, 6, 11, 10]), (⟨[1016, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 1016], ⟨#v[1, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 178⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[3064, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 1016], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 178⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[178]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 178) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 178) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 178) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 178) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 18) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 178 := by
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

end Chunk0214

namespace Chunk0215

def targetRow : Rows := [1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 1080]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 1080], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 179⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[179]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 179) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 179) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 179) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 179) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexLeft modelSplit05_07Length (i := 19) (by decide)]
  unfold modelSplit05_07
  rw [modelIndexLeft modelLeaf05Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 179 := by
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

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
