module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk2256

def targetRow : Rows := [2040, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1837⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 8], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 2, 10]⟩, 1837⟩, #v[0, 1, 10, 3, 4, 5, 6, 7, 8, 9, 11, 2]), (⟨[3064, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 16], ⟨#v[0, 1, 11, 4, 3, 5, 6, 7, 8, 9, 2, 10]⟩, 1837⟩, #v[0, 1, 10, 4, 3, 5, 6, 7, 8, 9, 11, 2]), (⟨[3064, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 32], ⟨#v[0, 1, 11, 4, 5, 3, 6, 7, 8, 9, 2, 10]⟩, 1837⟩, #v[0, 1, 10, 5, 3, 4, 6, 7, 8, 9, 11, 2]), (⟨[3064, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 64], ⟨#v[0, 1, 11, 4, 5, 6, 3, 7, 8, 9, 2, 10]⟩, 1837⟩, #v[0, 1, 10, 6, 3, 4, 5, 7, 8, 9, 11, 2]), (⟨[3064, 3064, 248, 0, 0, 0, 0, 0, 0, 0, 2300, 128], ⟨#v[0, 1, 11, 4, 5, 6, 7, 3, 8, 9, 2, 10]⟩, 1837⟩, #v[0, 1, 10, 7, 3, 4, 5, 6, 8, 9, 11, 2])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1837]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1837) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 493) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 493) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 173) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexLeft modelSplit57_60Length (i := 13) (by decide)]
  unfold modelSplit57_60
  rw [modelIndexLeft modelLeaf57Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1837 := by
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

end Chunk2256

namespace Chunk2257

def targetRow : Rows := [2040, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 1032]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 1032], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1838⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 3064, 3320, 0, 0, 0, 0, 0, 0, 0, 2056, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1838⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3320, 2048, 0, 0, 0, 0, 0, 0, 2056, 0], ⟨#v[0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11, 3]⟩, 1838⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 3, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1838]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1838) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 494) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 494) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 174) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexLeft modelSplit57_60Length (i := 14) (by decide)]
  unfold modelSplit57_60
  rw [modelIndexLeft modelLeaf57Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1838 := by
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

end Chunk2257

namespace Chunk2258

def targetRow : Rows := [2040, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 1048]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 1048], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1839⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 1064], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1839⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 1096], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1839⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 1160], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1839⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 3064, 3320, 0, 0, 0, 0, 0, 0, 0, 2072, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1839⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3320, 0, 0, 0, 0, 0, 0, 0, 2072, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1839⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3320, 0, 2048, 0, 0, 0, 0, 0, 2072, 0], ⟨#v[0, 1, 2, 4, 10, 5, 6, 7, 8, 9, 11, 3]⟩, 1839⟩, #v[0, 1, 2, 11, 3, 5, 6, 7, 8, 9, 4, 10]), (⟨[3064, 3064, 3320, 2048, 0, 0, 0, 0, 0, 0, 2072, 0], ⟨#v[0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11, 3]⟩, 1839⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 3, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1839]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1839) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 495) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 495) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 175) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexLeft modelSplit57_60Length (i := 15) (by decide)]
  unfold modelSplit57_60
  rw [modelIndexLeft modelLeaf57Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1839 := by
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

end Chunk2258

namespace Chunk2259

def targetRow : Rows := [2040, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 1080]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 1080], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1840⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 1112], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1840⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 1128], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1840⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 1176], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1840⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2040, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 1192], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1840⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[2040, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 1224], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1840⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3064, 3064, 3320, 0, 0, 0, 0, 0, 0, 0, 2104, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1840⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3320, 0, 0, 0, 0, 0, 0, 0, 2104, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1840⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3320, 0, 0, 0, 0, 0, 0, 0, 2104, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1840⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3320, 0, 0, 2048, 0, 0, 0, 0, 2104, 0], ⟨#v[0, 1, 2, 4, 5, 10, 6, 7, 8, 9, 11, 3]⟩, 1840⟩, #v[0, 1, 2, 11, 3, 4, 6, 7, 8, 9, 5, 10]), (⟨[3064, 3064, 3320, 0, 2048, 0, 0, 0, 0, 0, 2104, 0], ⟨#v[0, 1, 2, 4, 10, 5, 6, 7, 8, 9, 11, 3]⟩, 1840⟩, #v[0, 1, 2, 11, 3, 5, 6, 7, 8, 9, 4, 10]), (⟨[3064, 3064, 3320, 2048, 0, 0, 0, 0, 0, 0, 2104, 0], ⟨#v[0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11, 3]⟩, 1840⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 3, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1840]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1840) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 496) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 496) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 176) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexLeft modelSplit57_60Length (i := 16) (by decide)]
  unfold modelSplit57_60
  rw [modelIndexLeft modelLeaf57Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1840 := by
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

end Chunk2259

namespace Chunk2260

def targetRow : Rows := [2040, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 1144]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 1144], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1841⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 1208], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1841⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2040, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 1240], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1841⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2040, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 1256], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1841⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3064, 3064, 3320, 0, 0, 0, 0, 0, 0, 0, 2168, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1841⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3320, 0, 0, 0, 0, 0, 0, 0, 2168, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1841⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3320, 0, 0, 0, 0, 0, 0, 0, 2168, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1841⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3320, 0, 0, 0, 0, 0, 0, 0, 2168, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1841⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3320, 0, 0, 0, 2048, 0, 0, 0, 2168, 0], ⟨#v[0, 1, 2, 4, 5, 6, 10, 7, 8, 9, 11, 3]⟩, 1841⟩, #v[0, 1, 2, 11, 3, 4, 5, 7, 8, 9, 6, 10]), (⟨[3064, 3064, 3320, 0, 0, 2048, 0, 0, 0, 0, 2168, 0], ⟨#v[0, 1, 2, 4, 5, 10, 6, 7, 8, 9, 11, 3]⟩, 1841⟩, #v[0, 1, 2, 11, 3, 4, 6, 7, 8, 9, 5, 10]), (⟨[3064, 3064, 3320, 0, 2048, 0, 0, 0, 0, 0, 2168, 0], ⟨#v[0, 1, 2, 4, 10, 5, 6, 7, 8, 9, 11, 3]⟩, 1841⟩, #v[0, 1, 2, 11, 3, 5, 6, 7, 8, 9, 4, 10]), (⟨[3064, 3064, 3320, 2048, 0, 0, 0, 0, 0, 0, 2168, 0], ⟨#v[0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11, 3]⟩, 1841⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 3, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1841]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1841) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 497) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 497) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 177) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexLeft modelSplit57_60Length (i := 17) (by decide)]
  unfold modelSplit57_60
  rw [modelIndexLeft modelLeaf57Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1841 := by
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

end Chunk2260

namespace Chunk2261

def targetRow : Rows := [2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1842⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 0, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1842⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1842⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1842⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1842⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1842⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 1842⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 2048, 0, 0, 0], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 10, 9, 11, 3]⟩, 1842⟩, #v[0, 1, 2, 11, 3, 4, 5, 6, 7, 9, 8, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 2048, 0, 0, 0, 0], ⟨#v[0, 1, 2, 4, 5, 6, 7, 10, 8, 9, 11, 3]⟩, 1842⟩, #v[0, 1, 2, 11, 3, 4, 5, 6, 8, 9, 7, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 2048, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 4, 5, 6, 10, 7, 8, 9, 11, 3]⟩, 1842⟩, #v[0, 1, 2, 11, 3, 4, 5, 7, 8, 9, 6, 10]), (⟨[3064, 3064, 3576, 0, 0, 2048, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 4, 5, 10, 6, 7, 8, 9, 11, 3]⟩, 1842⟩, #v[0, 1, 2, 11, 3, 4, 6, 7, 8, 9, 5, 10]), (⟨[3064, 3064, 3576, 0, 2048, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 4, 10, 5, 6, 7, 8, 9, 11, 3]⟩, 1842⟩, #v[0, 1, 2, 11, 3, 5, 6, 7, 8, 9, 4, 10]), (⟨[3064, 3064, 3576, 2048, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11, 3]⟩, 1842⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 3, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1842]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1842) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 498) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 498) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 178) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexLeft modelSplit57_60Length (i := 18) (by decide)]
  unfold modelSplit57_60
  rw [modelIndexLeft modelLeaf57Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1842 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk2261

namespace Chunk2262

def targetRow : Rows := [2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1843⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1843⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1843]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1843) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 499) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 499) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 179) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexLeft modelSplit57_60Length (i := 19) (by decide)]
  unfold modelSplit57_60
  rw [modelIndexLeft modelLeaf57Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1843 := by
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

end Chunk2262

namespace Chunk2263

def targetRow : Rows := [2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1844⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1844⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1844⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1844⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 1844⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1844⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1844⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1844⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1844⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 1844⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 2048, 0, 8, 0], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 10, 9, 11, 3]⟩, 1844⟩, #v[0, 1, 2, 11, 3, 4, 5, 6, 7, 9, 8, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 2048, 0, 0, 8, 0], ⟨#v[0, 1, 2, 4, 5, 6, 7, 10, 8, 9, 11, 3]⟩, 1844⟩, #v[0, 1, 2, 11, 3, 4, 5, 6, 8, 9, 7, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 2048, 0, 0, 0, 8, 0], ⟨#v[0, 1, 2, 4, 5, 6, 10, 7, 8, 9, 11, 3]⟩, 1844⟩, #v[0, 1, 2, 11, 3, 4, 5, 7, 8, 9, 6, 10]), (⟨[3064, 3064, 3576, 0, 0, 2048, 0, 0, 0, 0, 8, 0], ⟨#v[0, 1, 2, 4, 5, 10, 6, 7, 8, 9, 11, 3]⟩, 1844⟩, #v[0, 1, 2, 11, 3, 4, 6, 7, 8, 9, 5, 10]), (⟨[3064, 3064, 3576, 0, 2048, 0, 0, 0, 0, 0, 8, 0], ⟨#v[0, 1, 2, 4, 10, 5, 6, 7, 8, 9, 11, 3]⟩, 1844⟩, #v[0, 1, 2, 11, 3, 5, 6, 7, 8, 9, 4, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1844]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1844) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 500) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 500) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 180) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexLeft modelSplit57_60Length (i := 20) (by decide)]
  unfold modelSplit57_60
  rw [modelIndexLeft modelLeaf57Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1844 := by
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

end Chunk2263

namespace Chunk2264

def targetRow : Rows := [2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1845⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1845⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1845⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1845⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 264], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 1845⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 24, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1845⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 24, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1845⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1845]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1845) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 501) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 501) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 181) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexLeft modelSplit57_60Length (i := 21) (by decide)]
  unfold modelSplit57_60
  rw [modelIndexLeft modelLeaf57Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1845 := by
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

end Chunk2264

namespace Chunk2265

def targetRow : Rows := [2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 48], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1846⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 80], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1846⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 96], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1846⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 144], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1846⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 160], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1846⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 192], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1846⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 272], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 1846⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 288], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 1846⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 320], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 1846⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 384], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 1846⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 24, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1846⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 24, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1846⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 24, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1846⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 24, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 1846⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 2048, 0, 24, 0], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 10, 9, 11, 3]⟩, 1846⟩, #v[0, 1, 2, 11, 3, 4, 5, 6, 7, 9, 8, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 2048, 0, 0, 24, 0], ⟨#v[0, 1, 2, 4, 5, 6, 7, 10, 8, 9, 11, 3]⟩, 1846⟩, #v[0, 1, 2, 11, 3, 4, 5, 6, 8, 9, 7, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1846]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1846) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 502) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 502) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 182) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexLeft modelSplit57_60Length (i := 22) (by decide)]
  unfold modelSplit57_60
  rw [modelIndexLeft modelLeaf57Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1846 := by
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

end Chunk2265

namespace Chunk2266

def targetRow : Rows := [2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 3064, 3576, 0, 0, 0, 2048, 0, 0, 0, 24, 0], ⟨#v[0, 1, 2, 4, 5, 6, 10, 7, 8, 9, 11, 3]⟩, 1846⟩, #v[0, 1, 2, 11, 3, 4, 5, 7, 8, 9, 6, 10]), (⟨[3064, 3064, 3576, 0, 0, 2048, 0, 0, 0, 0, 24, 0], ⟨#v[0, 1, 2, 4, 5, 10, 6, 7, 8, 9, 11, 3]⟩, 1846⟩, #v[0, 1, 2, 11, 3, 4, 6, 7, 8, 9, 5, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1846]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1846) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 502) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 502) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 182) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexLeft modelSplit57_60Length (i := 22) (by decide)]
  unfold modelSplit57_60
  rw [modelIndexLeft modelLeaf57Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1846 := by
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

end Chunk2266

namespace Chunk2267

def targetRow : Rows := [2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1847⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1847⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1847⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1847⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1847⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1847⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 280], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 1847⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 296], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 1847⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 328], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 1847⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 392], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 1847⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 56, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1847⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 56, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1847⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 56, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1847⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1847]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1847) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 503) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 503) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 183) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexLeft modelSplit57_60Length (i := 23) (by decide)]
  unfold modelSplit57_60
  rw [modelIndexLeft modelLeaf57Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1847 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk2267

namespace Chunk2268

def targetRow : Rows := [2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 112], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1848⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 176], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1848⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 208], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1848⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 224], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1848⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 304], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1848⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 336], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 1848⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 352], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 1848⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 400], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1848⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 416], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 1848⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 448], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 1848⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 56, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1848⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 56, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1848⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 56, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 1848⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 2048, 0, 56, 0], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 10, 9, 11, 3]⟩, 1848⟩, #v[0, 1, 2, 11, 3, 4, 5, 6, 7, 9, 8, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 2048, 0, 0, 56, 0], ⟨#v[0, 1, 2, 4, 5, 6, 7, 10, 8, 9, 11, 3]⟩, 1848⟩, #v[0, 1, 2, 11, 3, 4, 5, 6, 8, 9, 7, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 2048, 0, 0, 0, 56, 0], ⟨#v[0, 1, 2, 4, 5, 6, 10, 7, 8, 9, 11, 3]⟩, 1848⟩, #v[0, 1, 2, 11, 3, 4, 5, 7, 8, 9, 6, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1848]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1848) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 504) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 504) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 184) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexLeft modelSplit57_60Length (i := 24) (by decide)]
  unfold modelSplit57_60
  rw [modelIndexLeft modelLeaf57Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1848 := by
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

end Chunk2268

namespace Chunk2269

def targetRow : Rows := [2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1849⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1849⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1849⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1849⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 312], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1849⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 344], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 1849⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 360], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 1849⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 408], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1849⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 424], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 1849⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 456], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 1849⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 120, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1849⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 120, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1849⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 120, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1849⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 120, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1849⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1849]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1849) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 505) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 505) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 185) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexLeft modelSplit57_60Length (i := 25) (by decide)]
  unfold modelSplit57_60
  rw [modelIndexLeft modelLeaf57Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1849 := by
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

end Chunk2269

namespace Chunk2270

def targetRow : Rows := [2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 240], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1850⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 368], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1850⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 432], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1850⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 464], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 1850⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 480], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 1850⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 120, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1850⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 120, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 1850⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 2048, 0, 120, 0], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 10, 9, 11, 3]⟩, 1850⟩, #v[0, 1, 2, 11, 3, 4, 5, 6, 7, 9, 8, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 2048, 0, 0, 120, 0], ⟨#v[0, 1, 2, 4, 5, 6, 7, 10, 8, 9, 11, 3]⟩, 1850⟩, #v[0, 1, 2, 11, 3, 4, 5, 6, 8, 9, 7, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1850]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1850) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 506) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 506) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 186) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexLeft modelSplit57_60Length (i := 26) (by decide)]
  unfold modelSplit57_60
  rw [modelIndexLeft modelLeaf57Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1850 := by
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

end Chunk2270

namespace Chunk2271

def targetRow : Rows := [2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1851⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1851⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 440], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1851⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 472], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 1851⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 488], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 1851⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 248, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1851⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 248, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1851⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 248, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1851⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 248, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1851⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 248, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1851⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1851]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1851) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 507) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 507) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 187) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexLeft modelSplit57_60Length (i := 27) (by decide)]
  unfold modelSplit57_60
  rw [modelIndexLeft modelLeaf57Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1851 := by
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

end Chunk2271

namespace Chunk2272

def targetRow : Rows := [2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 496]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 496], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1852⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 248, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 1852⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 2048, 0, 248, 0], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 10, 9, 11, 3]⟩, 1852⟩, #v[0, 1, 2, 11, 3, 4, 5, 6, 7, 9, 8, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1852]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1852) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 508) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 508) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 188) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexLeft modelSplit57_60Length (i := 28) (by decide)]
  unfold modelSplit57_60
  rw [modelIndexLeft modelLeaf57Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1852 := by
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

end Chunk2272

namespace Chunk2273

def targetRow : Rows := [2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 504]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1853⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 8], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 2, 10]⟩, 1853⟩, #v[0, 1, 10, 3, 4, 5, 6, 7, 8, 9, 11, 2]), (⟨[3064, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 16], ⟨#v[0, 1, 11, 4, 3, 5, 6, 7, 8, 9, 2, 10]⟩, 1853⟩, #v[0, 1, 10, 4, 3, 5, 6, 7, 8, 9, 11, 2]), (⟨[3064, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 32], ⟨#v[0, 1, 11, 4, 5, 3, 6, 7, 8, 9, 2, 10]⟩, 1853⟩, #v[0, 1, 10, 5, 3, 4, 6, 7, 8, 9, 11, 2]), (⟨[3064, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 64], ⟨#v[0, 1, 11, 4, 5, 6, 3, 7, 8, 9, 2, 10]⟩, 1853⟩, #v[0, 1, 10, 6, 3, 4, 5, 7, 8, 9, 11, 2]), (⟨[3064, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 128], ⟨#v[0, 1, 11, 4, 5, 6, 7, 3, 8, 9, 2, 10]⟩, 1853⟩, #v[0, 1, 10, 7, 3, 4, 5, 6, 8, 9, 11, 2]), (⟨[3064, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 2556, 256], ⟨#v[0, 1, 11, 4, 5, 6, 7, 8, 3, 9, 2, 10]⟩, 1853⟩, #v[0, 1, 10, 8, 3, 4, 5, 6, 7, 9, 11, 2])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1853]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1853) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 509) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 509) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 189) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexLeft modelSplit57_60Length (i := 29) (by decide)]
  unfold modelSplit57_60
  rw [modelIndexLeft modelLeaf57Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1853 := by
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

end Chunk2273

namespace Chunk2274

def targetRow : Rows := [2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1032]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1032], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1854⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2056, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1854⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 2048, 0, 0, 0, 0, 0, 0, 2056, 0], ⟨#v[0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11, 3]⟩, 1854⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 3, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1854]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1854) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 510) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 510) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 190) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexLeft modelSplit57_60Length (i := 30) (by decide)]
  unfold modelSplit57_60
  rw [modelIndexLeft modelLeaf57Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1854 := by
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

end Chunk2274

namespace Chunk2275

def targetRow : Rows := [2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1048]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1048], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1855⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1064], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1855⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1096], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1855⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1160], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1855⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1288], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 1855⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2072, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1855⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2072, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1855⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 2048, 0, 0, 0, 0, 0, 2072, 0], ⟨#v[0, 1, 2, 4, 10, 5, 6, 7, 8, 9, 11, 3]⟩, 1855⟩, #v[0, 1, 2, 11, 3, 5, 6, 7, 8, 9, 4, 10]), (⟨[3064, 3064, 3576, 2048, 0, 0, 0, 0, 0, 0, 2072, 0], ⟨#v[0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11, 3]⟩, 1855⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 3, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1855]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1855) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 511) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 511) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 191) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexLeft modelSplit57_60Length (i := 31) (by decide)]
  unfold modelSplit57_60
  rw [modelIndexLeft modelLeaf57Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1855 := by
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

end Chunk2275

namespace Chunk2276

def targetRow : Rows := [2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1080]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1080], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1856⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1112], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1856⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1128], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1856⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1176], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1856⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1192], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1856⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1224], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1856⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1304], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 1856⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1320], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 1856⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1352], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 1856⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1416], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 1856⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2104, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1856⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2104, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1856⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2104, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1856⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 2048, 0, 0, 0, 0, 2104, 0], ⟨#v[0, 1, 2, 4, 5, 10, 6, 7, 8, 9, 11, 3]⟩, 1856⟩, #v[0, 1, 2, 11, 3, 4, 6, 7, 8, 9, 5, 10]), (⟨[3064, 3064, 3576, 0, 2048, 0, 0, 0, 0, 0, 2104, 0], ⟨#v[0, 1, 2, 4, 10, 5, 6, 7, 8, 9, 11, 3]⟩, 1856⟩, #v[0, 1, 2, 11, 3, 5, 6, 7, 8, 9, 4, 10]), (⟨[3064, 3064, 3576, 2048, 0, 0, 0, 0, 0, 0, 2104, 0], ⟨#v[0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11, 3]⟩, 1856⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 3, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1856]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1856) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 512) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 512) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 192) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexLeft modelSplit57_60Length (i := 32) (by decide)]
  unfold modelSplit57_60
  rw [modelIndexRight modelLeaf57Length (i := 32) (by decide)]
  unfold modelSplit58_60
  rw [modelIndexLeft modelLeaf58Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1856 := by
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

end Chunk2276

namespace Chunk2277

def targetRow : Rows := [2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1144]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1144], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1857⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1208], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1857⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1240], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1857⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1256], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1857⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1336], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1857⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1368], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 1857⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1384], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 1857⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1432], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1857⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1448], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 1857⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1480], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 1857⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2168, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1857⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2168, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1857⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2168, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1857⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2168, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1857⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 2048, 0, 0, 0, 2168, 0], ⟨#v[0, 1, 2, 4, 5, 6, 10, 7, 8, 9, 11, 3]⟩, 1857⟩, #v[0, 1, 2, 11, 3, 4, 5, 7, 8, 9, 6, 10]), (⟨[3064, 3064, 3576, 0, 0, 2048, 0, 0, 0, 0, 2168, 0], ⟨#v[0, 1, 2, 4, 5, 10, 6, 7, 8, 9, 11, 3]⟩, 1857⟩, #v[0, 1, 2, 11, 3, 4, 6, 7, 8, 9, 5, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1857]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1857) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 513) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 513) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 193) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexLeft modelSplit57_60Length (i := 33) (by decide)]
  unfold modelSplit57_60
  rw [modelIndexRight modelLeaf57Length (i := 33) (by decide)]
  unfold modelSplit58_60
  rw [modelIndexLeft modelLeaf58Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1857 := by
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

end Chunk2277

namespace Chunk2278

def targetRow : Rows := [2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1144]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 3064, 3576, 0, 2048, 0, 0, 0, 0, 0, 2168, 0], ⟨#v[0, 1, 2, 4, 10, 5, 6, 7, 8, 9, 11, 3]⟩, 1857⟩, #v[0, 1, 2, 11, 3, 5, 6, 7, 8, 9, 4, 10]), (⟨[3064, 3064, 3576, 2048, 0, 0, 0, 0, 0, 0, 2168, 0], ⟨#v[0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11, 3]⟩, 1857⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 3, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1857]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1857) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 513) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 513) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 193) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexLeft modelSplit57_60Length (i := 33) (by decide)]
  unfold modelSplit57_60
  rw [modelIndexRight modelLeaf57Length (i := 33) (by decide)]
  unfold modelSplit58_60
  rw [modelIndexLeft modelLeaf58Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1857 := by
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

end Chunk2278

namespace Chunk2279

def targetRow : Rows := [2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1272]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1272], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1858⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1400], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1858⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1464], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1858⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1496], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 1858⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[2040, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1512], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 1858⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2296, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1858⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2296, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1858⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2296, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1858⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2296, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1858⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 0, 0, 0, 2296, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1858⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 0, 2048, 0, 0, 2296, 0], ⟨#v[0, 1, 2, 4, 5, 6, 7, 10, 8, 9, 11, 3]⟩, 1858⟩, #v[0, 1, 2, 11, 3, 4, 5, 6, 8, 9, 7, 10]), (⟨[3064, 3064, 3576, 0, 0, 0, 2048, 0, 0, 0, 2296, 0], ⟨#v[0, 1, 2, 4, 5, 6, 10, 7, 8, 9, 11, 3]⟩, 1858⟩, #v[0, 1, 2, 11, 3, 4, 5, 7, 8, 9, 6, 10]), (⟨[3064, 3064, 3576, 0, 0, 2048, 0, 0, 0, 0, 2296, 0], ⟨#v[0, 1, 2, 4, 5, 10, 6, 7, 8, 9, 11, 3]⟩, 1858⟩, #v[0, 1, 2, 11, 3, 4, 6, 7, 8, 9, 5, 10]), (⟨[3064, 3064, 3576, 0, 2048, 0, 0, 0, 0, 0, 2296, 0], ⟨#v[0, 1, 2, 4, 10, 5, 6, 7, 8, 9, 11, 3]⟩, 1858⟩, #v[0, 1, 2, 11, 3, 5, 6, 7, 8, 9, 4, 10]), (⟨[3064, 3064, 3576, 2048, 0, 0, 0, 0, 0, 0, 2296, 0], ⟨#v[0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11, 3]⟩, 1858⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 3, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1858]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1858) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 514) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 514) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 194) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexLeft modelSplit57_60Length (i := 34) (by decide)]
  unfold modelSplit57_60
  rw [modelIndexRight modelLeaf57Length (i := 34) (by decide)]
  unfold modelSplit58_60
  rw [modelIndexLeft modelLeaf58Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1858 := by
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

end Chunk2279

#print axioms Chunk2256.target_located
#print axioms Chunk2256.route_verified
#print axioms Chunk2257.target_located
#print axioms Chunk2257.route_verified
#print axioms Chunk2258.target_located
#print axioms Chunk2258.route_verified
#print axioms Chunk2259.target_located
#print axioms Chunk2259.route_verified
#print axioms Chunk2260.target_located
#print axioms Chunk2260.route_verified
#print axioms Chunk2261.target_located
#print axioms Chunk2261.route_verified
#print axioms Chunk2262.target_located
#print axioms Chunk2262.route_verified
#print axioms Chunk2263.target_located
#print axioms Chunk2263.route_verified
#print axioms Chunk2264.target_located
#print axioms Chunk2264.route_verified
#print axioms Chunk2265.target_located
#print axioms Chunk2265.route_verified
#print axioms Chunk2266.target_located
#print axioms Chunk2266.route_verified
#print axioms Chunk2267.target_located
#print axioms Chunk2267.route_verified
#print axioms Chunk2268.target_located
#print axioms Chunk2268.route_verified
#print axioms Chunk2269.target_located
#print axioms Chunk2269.route_verified
#print axioms Chunk2270.target_located
#print axioms Chunk2270.route_verified
#print axioms Chunk2271.target_located
#print axioms Chunk2271.route_verified
#print axioms Chunk2272.target_located
#print axioms Chunk2272.route_verified
#print axioms Chunk2273.target_located
#print axioms Chunk2273.route_verified
#print axioms Chunk2274.target_located
#print axioms Chunk2274.route_verified
#print axioms Chunk2275.target_located
#print axioms Chunk2275.route_verified
#print axioms Chunk2276.target_located
#print axioms Chunk2276.route_verified
#print axioms Chunk2277.target_located
#print axioms Chunk2277.route_verified
#print axioms Chunk2278.target_located
#print axioms Chunk2278.route_verified
#print axioms Chunk2279.target_located
#print axioms Chunk2279.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
