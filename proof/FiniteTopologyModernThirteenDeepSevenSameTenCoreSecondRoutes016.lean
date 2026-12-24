module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0384

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1048]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 9, 4, 10, 11]⟩, 315⟩, #v[0, 1, 2, 4, 9, 3, 5, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 9, 4, 10, 11]⟩, 315⟩, #v[0, 1, 2, 5, 9, 3, 4, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 9, 4, 10, 11]⟩, 315⟩, #v[0, 1, 2, 6, 9, 3, 4, 5, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 9, 4, 10, 11]⟩, 315⟩, #v[0, 1, 2, 7, 9, 3, 4, 5, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 2, 5, 6, 7, 8, 9, 3, 4, 10, 11]⟩, 315⟩, #v[0, 1, 2, 8, 9, 3, 4, 5, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2072, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 315⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[315]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 315) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 315) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 315) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 315) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexRight modelSplit05_07Length (i := 155) (by decide)]
  unfold modelSplit07_10
  rw [modelIndexRight modelLeaf07Length (i := 91) (by decide)]
  unfold modelSplit08_10
  rw [modelIndexRight modelLeaf08Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 315 := by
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

end Chunk0384

namespace Chunk0385

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1080]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1080], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 316⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1112], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 316⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1128], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 316⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 316⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1176], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 316⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1192], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 316⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 316⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1224], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 316⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 316⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 316⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1304], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 316⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1320], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 316⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 10, 11]⟩, 316⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1352], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 316⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 10, 11]⟩, 316⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 10, 11]⟩, 316⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[316]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 316) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 316) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 316) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 316) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexRight modelSplit05_07Length (i := 156) (by decide)]
  unfold modelSplit07_10
  rw [modelIndexRight modelLeaf07Length (i := 92) (by decide)]
  unfold modelSplit08_10
  rw [modelIndexRight modelLeaf08Length (i := 60) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 316 := by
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

end Chunk0385

namespace Chunk0386

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1080]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1416], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 316⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 10, 11]⟩, 316⟩, #v[0, 1, 2, 4, 7, 8, 3, 5, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 10, 11]⟩, 316⟩, #v[0, 1, 2, 5, 7, 8, 3, 4, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11]⟩, 316⟩, #v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1560], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 316⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1576], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 9, 5, 10, 11]⟩, 316⟩, #v[0, 1, 2, 3, 5, 9, 4, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 9, 5, 10, 11]⟩, 316⟩, #v[0, 1, 2, 4, 5, 9, 3, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1608], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 9, 5, 10, 11]⟩, 316⟩, #v[0, 1, 2, 3, 6, 9, 4, 5, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 9, 5, 10, 11]⟩, 316⟩, #v[0, 1, 2, 4, 6, 9, 3, 5, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 9, 5, 10, 11]⟩, 316⟩, #v[0, 1, 2, 5, 6, 9, 3, 4, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1672], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 9, 5, 10, 11]⟩, 316⟩, #v[0, 1, 2, 3, 7, 9, 4, 5, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 9, 5, 10, 11]⟩, 316⟩, #v[0, 1, 2, 4, 7, 9, 3, 5, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 9, 5, 10, 11]⟩, 316⟩, #v[0, 1, 2, 5, 7, 9, 3, 4, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 9, 5, 10, 11]⟩, 316⟩, #v[0, 1, 2, 6, 7, 9, 3, 4, 5, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1800], ⟨#v[0, 1, 2, 3, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 316⟩, #v[0, 1, 2, 3, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[0, 1, 2, 6, 3, 7, 8, 9, 4, 5, 10, 11]⟩, 316⟩, #v[0, 1, 2, 4, 8, 9, 3, 5, 6, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[316]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 316) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 316) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 316) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 316) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexRight modelSplit05_07Length (i := 156) (by decide)]
  unfold modelSplit07_10
  rw [modelIndexRight modelLeaf07Length (i := 92) (by decide)]
  unfold modelSplit08_10
  rw [modelIndexRight modelLeaf08Length (i := 60) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 316 := by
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

end Chunk0386

namespace Chunk0387

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1080]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 1, 2, 6, 7, 3, 8, 9, 4, 5, 10, 11]⟩, 316⟩, #v[0, 1, 2, 5, 8, 9, 3, 4, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 1, 2, 6, 7, 8, 3, 9, 4, 5, 10, 11]⟩, 316⟩, #v[0, 1, 2, 6, 8, 9, 3, 4, 5, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 6, 7, 8, 9, 3, 4, 5, 10, 11]⟩, 316⟩, #v[0, 1, 2, 7, 8, 9, 3, 4, 5, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2104, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 316⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[316]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 316) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 316) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 316) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 316) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexRight modelSplit05_07Length (i := 156) (by decide)]
  unfold modelSplit07_10
  rw [modelIndexRight modelLeaf07Length (i := 92) (by decide)]
  unfold modelSplit08_10
  rw [modelIndexRight modelLeaf08Length (i := 60) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 316 := by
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

end Chunk0387

namespace Chunk0388

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1144]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1144], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 317⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1208], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 317⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1240], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 317⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1256], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 317⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 317⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1336], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 317⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1368], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 317⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1384], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 317⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[0, 1, 2, 7, 3, 4, 5, 8, 6, 9, 10, 11]⟩, 317⟩, #v[0, 1, 2, 4, 5, 6, 8, 3, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1432], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 317⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1448], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 317⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[0, 1, 2, 7, 3, 4, 8, 5, 6, 9, 10, 11]⟩, 317⟩, #v[0, 1, 2, 4, 5, 7, 8, 3, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1480], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 317⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[0, 1, 2, 7, 3, 8, 4, 5, 6, 9, 10, 11]⟩, 317⟩, #v[0, 1, 2, 4, 6, 7, 8, 3, 5, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 10, 11]⟩, 317⟩, #v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1592], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 317⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[317]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 317) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 317) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 317) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 317) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexRight modelSplit05_07Length (i := 157) (by decide)]
  unfold modelSplit07_10
  rw [modelIndexRight modelLeaf07Length (i := 93) (by decide)]
  unfold modelSplit08_10
  rw [modelIndexRight modelLeaf08Length (i := 61) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 317 := by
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

end Chunk0388

namespace Chunk0389

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1144]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1624], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10, 11]⟩, 317⟩, #v[0, 1, 2, 3, 4, 6, 9, 5, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1640], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 9, 6, 10, 11]⟩, 317⟩, #v[0, 1, 2, 3, 5, 6, 9, 4, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[0, 1, 2, 7, 3, 4, 5, 8, 9, 6, 10, 11]⟩, 317⟩, #v[0, 1, 2, 4, 5, 6, 9, 3, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1688], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10, 11]⟩, 317⟩, #v[0, 1, 2, 3, 4, 7, 9, 5, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1704], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 9, 6, 10, 11]⟩, 317⟩, #v[0, 1, 2, 3, 5, 7, 9, 4, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[0, 1, 2, 7, 3, 4, 8, 5, 9, 6, 10, 11]⟩, 317⟩, #v[0, 1, 2, 4, 5, 7, 9, 3, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1736], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 9, 6, 10, 11]⟩, 317⟩, #v[0, 1, 2, 3, 6, 7, 9, 4, 5, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[0, 1, 2, 7, 3, 8, 4, 5, 9, 6, 10, 11]⟩, 317⟩, #v[0, 1, 2, 4, 6, 7, 9, 3, 5, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[0, 1, 2, 7, 8, 3, 4, 5, 9, 6, 10, 11]⟩, 317⟩, #v[0, 1, 2, 5, 6, 7, 9, 3, 4, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1816], ⟨#v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]⟩, 317⟩, #v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1832], ⟨#v[0, 1, 2, 3, 7, 4, 8, 9, 5, 6, 10, 11]⟩, 317⟩, #v[0, 1, 2, 3, 5, 8, 9, 4, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[0, 1, 2, 7, 3, 4, 8, 9, 5, 6, 10, 11]⟩, 317⟩, #v[0, 1, 2, 4, 5, 8, 9, 3, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1864], ⟨#v[0, 1, 2, 3, 7, 8, 4, 9, 5, 6, 10, 11]⟩, 317⟩, #v[0, 1, 2, 3, 6, 8, 9, 4, 5, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[0, 1, 2, 7, 3, 8, 4, 9, 5, 6, 10, 11]⟩, 317⟩, #v[0, 1, 2, 4, 6, 8, 9, 3, 5, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[0, 1, 2, 7, 8, 3, 4, 9, 5, 6, 10, 11]⟩, 317⟩, #v[0, 1, 2, 5, 6, 8, 9, 3, 4, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1928], ⟨#v[0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11]⟩, 317⟩, #v[0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[317]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 317) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 317) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 317) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 317) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexRight modelSplit05_07Length (i := 157) (by decide)]
  unfold modelSplit07_10
  rw [modelIndexRight modelLeaf07Length (i := 93) (by decide)]
  unfold modelSplit08_10
  rw [modelIndexRight modelLeaf08Length (i := 61) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 317 := by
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

end Chunk0389

namespace Chunk0390

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1144]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1936], ⟨#v[0, 1, 2, 7, 3, 8, 9, 4, 5, 6, 10, 11]⟩, 317⟩, #v[0, 1, 2, 4, 7, 8, 9, 3, 5, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[0, 1, 2, 7, 8, 3, 9, 4, 5, 6, 10, 11]⟩, 317⟩, #v[0, 1, 2, 5, 7, 8, 9, 3, 4, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[0, 1, 2, 7, 8, 9, 3, 4, 5, 6, 10, 11]⟩, 317⟩, #v[0, 1, 2, 6, 7, 8, 9, 3, 4, 5, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2168, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 317⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[317]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 317) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 317) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 317) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 317) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexRight modelSplit05_07Length (i := 157) (by decide)]
  unfold modelSplit07_10
  rw [modelIndexRight modelLeaf07Length (i := 93) (by decide)]
  unfold modelSplit08_10
  rw [modelIndexRight modelLeaf08Length (i := 61) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 317 := by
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

end Chunk0390

namespace Chunk0391

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1272]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1272], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 318⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1400], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 318⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1464], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 318⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1496], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 318⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1512], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 318⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1520], ⟨#v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11]⟩, 318⟩, #v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1656], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 318⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1720], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 318⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1752], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10, 11]⟩, 318⟩, #v[0, 1, 2, 3, 4, 6, 7, 9, 5, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1768], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 9, 7, 10, 11]⟩, 318⟩, #v[0, 1, 2, 3, 5, 6, 7, 9, 4, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1776], ⟨#v[0, 1, 2, 8, 3, 4, 5, 6, 9, 7, 10, 11]⟩, 318⟩, #v[0, 1, 2, 4, 5, 6, 7, 9, 3, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1848], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 318⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1880], ⟨#v[0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10, 11]⟩, 318⟩, #v[0, 1, 2, 3, 4, 6, 8, 9, 5, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1896], ⟨#v[0, 1, 2, 3, 8, 4, 5, 9, 6, 7, 10, 11]⟩, 318⟩, #v[0, 1, 2, 3, 5, 6, 8, 9, 4, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1904], ⟨#v[0, 1, 2, 8, 3, 4, 5, 9, 6, 7, 10, 11]⟩, 318⟩, #v[0, 1, 2, 4, 5, 6, 8, 9, 3, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1944], ⟨#v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]⟩, 318⟩, #v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[318]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 318) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 318) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 318) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 318) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexRight modelSplit05_07Length (i := 158) (by decide)]
  unfold modelSplit07_10
  rw [modelIndexRight modelLeaf07Length (i := 94) (by decide)]
  unfold modelSplit08_10
  rw [modelIndexRight modelLeaf08Length (i := 62) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 318 := by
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

end Chunk0391

namespace Chunk0392

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1272]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1960], ⟨#v[0, 1, 2, 3, 8, 4, 9, 5, 6, 7, 10, 11]⟩, 318⟩, #v[0, 1, 2, 3, 5, 7, 8, 9, 4, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1968], ⟨#v[0, 1, 2, 8, 3, 4, 9, 5, 6, 7, 10, 11]⟩, 318⟩, #v[0, 1, 2, 4, 5, 7, 8, 9, 3, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1992], ⟨#v[0, 1, 2, 3, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 318⟩, #v[0, 1, 2, 3, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 2000], ⟨#v[0, 1, 2, 8, 3, 9, 4, 5, 6, 7, 10, 11]⟩, 318⟩, #v[0, 1, 2, 4, 6, 7, 8, 9, 3, 5, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 2016], ⟨#v[0, 1, 2, 8, 9, 3, 4, 5, 6, 7, 10, 11]⟩, 318⟩, #v[0, 1, 2, 5, 6, 7, 8, 9, 3, 4, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2296, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 318⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[318]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 318) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 318) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 318) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 318) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexRight modelSplit05_07Length (i := 158) (by decide)]
  unfold modelSplit07_10
  rw [modelIndexRight modelLeaf07Length (i := 94) (by decide)]
  unfold modelSplit08_10
  rw [modelIndexRight modelLeaf08Length (i := 62) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 318 := by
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

end Chunk0392

namespace Chunk0393

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1528]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1528], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 319⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1784], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 319⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1912], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 319⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1976], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 319⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 2008], ⟨#v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]⟩, 319⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 2024], ⟨#v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11]⟩, 319⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 2032], ⟨#v[0, 1, 2, 9, 3, 4, 5, 6, 7, 8, 10, 11]⟩, 319⟩, #v[0, 1, 2, 4, 5, 6, 7, 8, 9, 3, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 2552, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 319⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[319]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 319) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 319) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexLeft modelSplit00_10Length (i := 319) (by decide)]
  unfold modelSplit00_10
  rw [modelIndexRight modelSplit00_05Length (i := 319) (by decide)]
  unfold modelSplit05_10
  rw [modelIndexRight modelSplit05_07Length (i := 159) (by decide)]
  unfold modelSplit07_10
  rw [modelIndexRight modelLeaf07Length (i := 95) (by decide)]
  unfold modelSplit08_10
  rw [modelIndexRight modelLeaf08Length (i := 63) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 319 := by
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

end Chunk0393

namespace Chunk0394

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 320⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[320]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 320) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 320) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 320) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 0) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 0) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 320 := by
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

end Chunk0394

namespace Chunk0395

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 321⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 321⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 321⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 321⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 321⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 512], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 321⟩, #v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[321]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 321) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 321) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 321) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 1) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 1) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 321 := by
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

end Chunk0395

namespace Chunk0396

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 322⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 322⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 322⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 322⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 264], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 322⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 520], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 322⟩, #v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 322⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 322⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[322]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 322) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 322) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 322) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 2) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 2) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 322 := by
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

end Chunk0396

namespace Chunk0397

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 48], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 323⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 80], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 323⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 96], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 323⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 144], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 323⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 160], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 323⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 192], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 323⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 272], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 323⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 288], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 323⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 320], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 323⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 384], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 323⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 528], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 323⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 544], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 9, 5, 10, 11]⟩, 323⟩, #v[0, 1, 2, 3, 5, 9, 4, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 576], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 9, 5, 10, 11]⟩, 323⟩, #v[0, 1, 2, 3, 6, 9, 4, 5, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 640], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 9, 5, 10, 11]⟩, 323⟩, #v[0, 1, 2, 3, 7, 9, 4, 5, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 768], ⟨#v[0, 1, 2, 3, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 323⟩, #v[0, 1, 2, 3, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 323⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[323]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 323) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 323) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 323) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 3) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 3) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 323 := by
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

end Chunk0397

namespace Chunk0398

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 323⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 323⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 323⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 24, 512], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩, 323⟩, #v[0, 1, 2, 9, 3, 4, 5, 6, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[323]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 323) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 323) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 323) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 3) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 3) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 323 := by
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

end Chunk0398

namespace Chunk0399

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 324⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 324⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 324⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 324⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 324⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 324⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 280], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 324⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 296], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 324⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 328], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 324⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 392], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 324⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 536], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 324⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 552], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 9, 5, 10, 11]⟩, 324⟩, #v[0, 1, 2, 3, 5, 9, 4, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 584], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 9, 5, 10, 11]⟩, 324⟩, #v[0, 1, 2, 3, 6, 9, 4, 5, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 648], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 9, 5, 10, 11]⟩, 324⟩, #v[0, 1, 2, 3, 7, 9, 4, 5, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 776], ⟨#v[0, 1, 2, 3, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 324⟩, #v[0, 1, 2, 3, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 324⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[324]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 324) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 324) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 324) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 4) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 4) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 324 := by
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

end Chunk0399

namespace Chunk0400

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 324⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 324⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[324]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 324) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 324) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 324) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 4) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 4) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 324 := by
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

end Chunk0400

namespace Chunk0401

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 112], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 325⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 176], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 325⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 208], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 325⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 224], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 325⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 304], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 325⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 336], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 325⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 352], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 325⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 400], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 325⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 416], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 325⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 448], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 325⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 560], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 325⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 592], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10, 11]⟩, 325⟩, #v[0, 1, 2, 3, 4, 6, 9, 5, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 608], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 9, 6, 10, 11]⟩, 325⟩, #v[0, 1, 2, 3, 5, 6, 9, 4, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 656], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10, 11]⟩, 325⟩, #v[0, 1, 2, 3, 4, 7, 9, 5, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 672], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 9, 6, 10, 11]⟩, 325⟩, #v[0, 1, 2, 3, 5, 7, 9, 4, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 704], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 9, 6, 10, 11]⟩, 325⟩, #v[0, 1, 2, 3, 6, 7, 9, 4, 5, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[325]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 325) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 325) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 325) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 5) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 5) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 325 := by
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

end Chunk0401

namespace Chunk0402

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 784], ⟨#v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]⟩, 325⟩, #v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 800], ⟨#v[0, 1, 2, 3, 7, 4, 8, 9, 5, 6, 10, 11]⟩, 325⟩, #v[0, 1, 2, 3, 5, 8, 9, 4, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 832], ⟨#v[0, 1, 2, 3, 7, 8, 4, 9, 5, 6, 10, 11]⟩, 325⟩, #v[0, 1, 2, 3, 6, 8, 9, 4, 5, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 896], ⟨#v[0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11]⟩, 325⟩, #v[0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 325⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 325⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 325⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 56, 512], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩, 325⟩, #v[0, 1, 2, 9, 3, 4, 5, 6, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[325]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 325) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 325) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 325) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 5) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 5) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 325 := by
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

end Chunk0402

namespace Chunk0403

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 326⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 326⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 326⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 326⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 312], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 326⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 344], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 326⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 360], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 326⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 408], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 326⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 424], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 326⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 456], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 326⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 568], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 326⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 600], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10, 11]⟩, 326⟩, #v[0, 1, 2, 3, 4, 6, 9, 5, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 616], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 9, 6, 10, 11]⟩, 326⟩, #v[0, 1, 2, 3, 5, 6, 9, 4, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 664], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10, 11]⟩, 326⟩, #v[0, 1, 2, 3, 4, 7, 9, 5, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 680], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 9, 6, 10, 11]⟩, 326⟩, #v[0, 1, 2, 3, 5, 7, 9, 4, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 712], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 9, 6, 10, 11]⟩, 326⟩, #v[0, 1, 2, 3, 6, 7, 9, 4, 5, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[326]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 326) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 326) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 326) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 6) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 6) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 326 := by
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

end Chunk0403

namespace Chunk0404

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 792], ⟨#v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]⟩, 326⟩, #v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 808], ⟨#v[0, 1, 2, 3, 7, 4, 8, 9, 5, 6, 10, 11]⟩, 326⟩, #v[0, 1, 2, 3, 5, 8, 9, 4, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 840], ⟨#v[0, 1, 2, 3, 7, 8, 4, 9, 5, 6, 10, 11]⟩, 326⟩, #v[0, 1, 2, 3, 6, 8, 9, 4, 5, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 904], ⟨#v[0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11]⟩, 326⟩, #v[0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 326⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 326⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 326⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 326⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[326]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 326) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 326) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 326) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 6) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 6) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 326 := by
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

end Chunk0404

namespace Chunk0405

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 240], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 327⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 368], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 327⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 432], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 327⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 464], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 327⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 480], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 327⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 624], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 327⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 688], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 327⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 720], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10, 11]⟩, 327⟩, #v[0, 1, 2, 3, 4, 6, 7, 9, 5, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 736], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 9, 7, 10, 11]⟩, 327⟩, #v[0, 1, 2, 3, 5, 6, 7, 9, 4, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 816], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 327⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 848], ⟨#v[0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10, 11]⟩, 327⟩, #v[0, 1, 2, 3, 4, 6, 8, 9, 5, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 864], ⟨#v[0, 1, 2, 3, 8, 4, 5, 9, 6, 7, 10, 11]⟩, 327⟩, #v[0, 1, 2, 3, 5, 6, 8, 9, 4, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 912], ⟨#v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]⟩, 327⟩, #v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 928], ⟨#v[0, 1, 2, 3, 8, 4, 9, 5, 6, 7, 10, 11]⟩, 327⟩, #v[0, 1, 2, 3, 5, 7, 8, 9, 4, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 960], ⟨#v[0, 1, 2, 3, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 327⟩, #v[0, 1, 2, 3, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 327⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[327]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 327) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 327) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 327) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 7) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 7) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 327 := by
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

end Chunk0405

namespace Chunk0406

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 327⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 120, 512], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩, 327⟩, #v[0, 1, 2, 9, 3, 4, 5, 6, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[327]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 327) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 327) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 327) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 7) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 7) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 327 := by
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

end Chunk0406

namespace Chunk0407

def targetRow : Rows := [1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 328⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 328⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 440], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 328⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 472], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 328⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 488], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 328⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 328⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 696], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 328⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 728], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10, 11]⟩, 328⟩, #v[0, 1, 2, 3, 4, 6, 7, 9, 5, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 744], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 9, 7, 10, 11]⟩, 328⟩, #v[0, 1, 2, 3, 5, 6, 7, 9, 4, 8, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 824], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 328⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 856], ⟨#v[0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10, 11]⟩, 328⟩, #v[0, 1, 2, 3, 4, 6, 8, 9, 5, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 872], ⟨#v[0, 1, 2, 3, 8, 4, 5, 9, 6, 7, 10, 11]⟩, 328⟩, #v[0, 1, 2, 3, 5, 6, 8, 9, 4, 7, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 920], ⟨#v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]⟩, 328⟩, #v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 936], ⟨#v[0, 1, 2, 3, 8, 4, 9, 5, 6, 7, 10, 11]⟩, 328⟩, #v[0, 1, 2, 3, 5, 7, 8, 9, 4, 6, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 968], ⟨#v[0, 1, 2, 3, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 328⟩, #v[0, 1, 2, 3, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[1016, 1016, 4088, 0, 0, 0, 0, 0, 0, 0, 248, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 328⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[328]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 328) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 328) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 328) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexLeft modelSplit10_15Length (i := 8) (by decide)]
  unfold modelSplit10_15
  rw [modelIndexLeft modelSplit10_12Length (i := 8) (by decide)]
  unfold modelSplit10_12
  rw [modelIndexLeft modelLeaf10Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 328 := by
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

end Chunk0407

#print axioms Chunk0384.target_located
#print axioms Chunk0384.route_verified
#print axioms Chunk0385.target_located
#print axioms Chunk0385.route_verified
#print axioms Chunk0386.target_located
#print axioms Chunk0386.route_verified
#print axioms Chunk0387.target_located
#print axioms Chunk0387.route_verified
#print axioms Chunk0388.target_located
#print axioms Chunk0388.route_verified
#print axioms Chunk0389.target_located
#print axioms Chunk0389.route_verified
#print axioms Chunk0390.target_located
#print axioms Chunk0390.route_verified
#print axioms Chunk0391.target_located
#print axioms Chunk0391.route_verified
#print axioms Chunk0392.target_located
#print axioms Chunk0392.route_verified
#print axioms Chunk0393.target_located
#print axioms Chunk0393.route_verified
#print axioms Chunk0394.target_located
#print axioms Chunk0394.route_verified
#print axioms Chunk0395.target_located
#print axioms Chunk0395.route_verified
#print axioms Chunk0396.target_located
#print axioms Chunk0396.route_verified
#print axioms Chunk0397.target_located
#print axioms Chunk0397.route_verified
#print axioms Chunk0398.target_located
#print axioms Chunk0398.route_verified
#print axioms Chunk0399.target_located
#print axioms Chunk0399.route_verified
#print axioms Chunk0400.target_located
#print axioms Chunk0400.route_verified
#print axioms Chunk0401.target_located
#print axioms Chunk0401.route_verified
#print axioms Chunk0402.target_located
#print axioms Chunk0402.route_verified
#print axioms Chunk0403.target_located
#print axioms Chunk0403.route_verified
#print axioms Chunk0404.target_located
#print axioms Chunk0404.route_verified
#print axioms Chunk0405.target_located
#print axioms Chunk0405.route_verified
#print axioms Chunk0406.target_located
#print axioms Chunk0406.route_verified
#print axioms Chunk0407.target_located
#print axioms Chunk0407.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
