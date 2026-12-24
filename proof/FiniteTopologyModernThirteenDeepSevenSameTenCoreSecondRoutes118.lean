module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk2832

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 504]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2292⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 280], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2292⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 296], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 2292⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 304], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 2292⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 328], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 2292⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 336], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 2292⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 352], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 2292⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 392], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 2292⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 400], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 2292⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 416], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 2292⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 448], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 2292⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2292]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2292) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 948) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 276) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 276) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 116) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 52) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2292 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk2832

namespace Chunk2833

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 536]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2293⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2293]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2293) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 949) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 277) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 277) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 117) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 53) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2293 := by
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

end Chunk2833

namespace Chunk2834

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 552]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 552], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2294⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 560], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2294⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 584], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2294⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 592], ⟨#v[0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11]⟩, 2294⟩, #v[0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 648], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2294⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 656], ⟨#v[0, 1, 2, 4, 3, 6, 7, 5, 8, 9, 10, 11]⟩, 2294⟩, #v[0, 1, 2, 4, 3, 7, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2294]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2294) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 950) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 278) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 278) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 118) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 54) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2294 := by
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

end Chunk2834

namespace Chunk2835

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 568]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2295⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2295⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2295⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 2295⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 552], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]⟩, 2295⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 560], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]⟩, 2295⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2295]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2295) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 951) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 279) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 279) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 119) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 55) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2295 := by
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

end Chunk2835

namespace Chunk2836

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 608]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 608], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2296⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 672], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2296⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 704], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2296⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2296]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2296) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 952) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 280) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 280) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 120) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 56) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2296 := by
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

end Chunk2836

namespace Chunk2837

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 616]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 616], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2297⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 624], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2297⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 680], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2297⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 688], ⟨#v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]⟩, 2297⟩, #v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 712], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2297⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 720], ⟨#v[0, 1, 2, 4, 3, 7, 5, 6, 8, 9, 10, 11]⟩, 2297⟩, #v[0, 1, 2, 4, 3, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 584], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]⟩, 2297⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 592], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10]⟩, 2297⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 608], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]⟩, 2297⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 648], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]⟩, 2297⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 656], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 9, 8, 11, 10]⟩, 2297⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 672], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 9, 8, 11, 10]⟩, 2297⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2297]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2297) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 953) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 281) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 281) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 121) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 57) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2297 := by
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

end Chunk2837

namespace Chunk2838

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 632]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2298⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2298⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 728], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2298⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 2298⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 552], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]⟩, 2298⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 560], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]⟩, 2298⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 584], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]⟩, 2298⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 592], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10]⟩, 2298⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 608], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]⟩, 2298⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2298]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2298) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 954) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 282) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 282) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 122) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 58) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2298 := by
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

end Chunk2838

namespace Chunk2839

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 736]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 736], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2299⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]⟩, 2299⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2299]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2299) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 955) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 283) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 283) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 123) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 59) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2299 := by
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

end Chunk2839

namespace Chunk2840

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 744]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 744], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2300⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 752], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2300⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 648], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]⟩, 2300⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 656], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 9, 8, 11, 10]⟩, 2300⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 672], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 9, 8, 11, 10]⟩, 2300⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]⟩, 2300⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2300]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2300) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 956) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 284) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 284) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 124) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 60) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2300 := by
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

end Chunk2840

namespace Chunk2841

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 760]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2301⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 2301⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 552], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]⟩, 2301⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 560], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]⟩, 2301⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 584], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]⟩, 2301⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 592], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10]⟩, 2301⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 608], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]⟩, 2301⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 648], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]⟩, 2301⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 656], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 9, 8, 11, 10]⟩, 2301⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 672], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 9, 8, 11, 10]⟩, 2301⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]⟩, 2301⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2301]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2301) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 957) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 285) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 285) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 125) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 61) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2301 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk2841

namespace Chunk2842

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 768]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2302⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 280], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2302⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 296], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 2302⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 304], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 2302⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 328], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 2302⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 336], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 2302⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 352], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 2302⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 392], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 2302⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 400], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 2302⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 416], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 2302⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 448], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 2302⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 2302⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 552], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]⟩, 2302⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 560], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]⟩, 2302⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 584], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]⟩, 2302⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 592], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10]⟩, 2302⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2302]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2302) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 958) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 286) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 286) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 126) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 62) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2302 := by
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

end Chunk2842

namespace Chunk2843

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 768]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 608], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]⟩, 2302⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 648], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]⟩, 2302⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 656], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 9, 8, 11, 10]⟩, 2302⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 672], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 9, 8, 11, 10]⟩, 2302⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]⟩, 2302⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2302]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2302) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 958) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 286) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 286) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 126) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 62) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2302 := by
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

end Chunk2843

namespace Chunk2844

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 776]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 776], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2303⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 784], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2303⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 280], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2303⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 296], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 2303⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 328], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 2303⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 392], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 2303⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 2303⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 552], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]⟩, 2303⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 584], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]⟩, 2303⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 648], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]⟩, 2303⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2303]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2303) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 959) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 287) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 287) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 127) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 63) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2303 := by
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

end Chunk2844

namespace Chunk2845

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 792]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2304⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 280], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2304⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 2304⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2304]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2304) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 960) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 288) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 288) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 128) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 64) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexRight modelLeaf71Length (i := 32) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2304 := by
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

end Chunk2845

namespace Chunk2846

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 800]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 800], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2305⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 832], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2305⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 896], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2305⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 304], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 2305⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 336], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 2305⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 352], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 2305⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 400], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 2305⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 416], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 2305⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 448], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 2305⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 560], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]⟩, 2305⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 592], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10]⟩, 2305⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 608], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]⟩, 2305⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 656], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 9, 8, 11, 10]⟩, 2305⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 672], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 9, 8, 11, 10]⟩, 2305⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]⟩, 2305⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2305]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2305) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 961) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 289) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 289) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 129) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 65) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexRight modelLeaf71Length (i := 33) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2305 := by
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

end Chunk2846

namespace Chunk2847

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 808]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 808], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2306⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 816], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2306⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 840], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2306⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 848], ⟨#v[0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11]⟩, 2306⟩, #v[0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 904], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2306⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 912], ⟨#v[0, 1, 2, 4, 3, 6, 7, 5, 8, 9, 10, 11]⟩, 2306⟩, #v[0, 1, 2, 4, 3, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 296], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 2306⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 304], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 2306⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 328], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 2306⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 336], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 2306⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 392], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 2306⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 400], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 2306⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 552], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]⟩, 2306⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 560], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]⟩, 2306⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 584], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]⟩, 2306⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 592], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10]⟩, 2306⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2306]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2306) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 962) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 290) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 290) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 130) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 66) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexRight modelLeaf71Length (i := 34) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2306 := by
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

end Chunk2847

namespace Chunk2848

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 808]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 648], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]⟩, 2306⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 656], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 9, 8, 11, 10]⟩, 2306⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2306]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2306) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 962) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 290) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 290) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 130) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 66) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexRight modelLeaf71Length (i := 34) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2306 := by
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

end Chunk2848

namespace Chunk2849

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 824]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2307⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 856], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2307⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 920], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2307⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 280], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2307⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 296], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 2307⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 304], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 2307⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 2307⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 552], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]⟩, 2307⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 560], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]⟩, 2307⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2307]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2307) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 963) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 291) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 291) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 131) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 67) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexRight modelLeaf71Length (i := 35) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2307 := by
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

end Chunk2849

namespace Chunk2850

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 864]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 864], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2308⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 928], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2308⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 960], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2308⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 352], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 2308⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 416], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 2308⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 448], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 2308⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 608], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]⟩, 2308⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 672], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 9, 8, 11, 10]⟩, 2308⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]⟩, 2308⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2308]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2308) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 964) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 292) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 292) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 132) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 68) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexRight modelLeaf71Length (i := 36) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2308 := by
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

end Chunk2850

namespace Chunk2851

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 872]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 872], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2309⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 880], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2309⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 936], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2309⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 944], ⟨#v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]⟩, 2309⟩, #v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 968], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2309⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 976], ⟨#v[0, 1, 2, 4, 3, 7, 5, 6, 8, 9, 10, 11]⟩, 2309⟩, #v[0, 1, 2, 4, 3, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 328], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 2309⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 336], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 2309⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 352], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 2309⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 392], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 2309⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 400], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 2309⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 416], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 2309⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 584], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]⟩, 2309⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 592], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10]⟩, 2309⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 608], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]⟩, 2309⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 648], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]⟩, 2309⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2309]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2309) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 965) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 293) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 293) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 133) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 69) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexRight modelLeaf71Length (i := 37) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2309 := by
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

end Chunk2851

namespace Chunk2852

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 872]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 656], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 9, 8, 11, 10]⟩, 2309⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 672], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 9, 8, 11, 10]⟩, 2309⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2309]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2309) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 965) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 293) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 293) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 133) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 69) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexRight modelLeaf71Length (i := 37) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2309 := by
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

end Chunk2852

namespace Chunk2853

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 888]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2310⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 952], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2310⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 984], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2310⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 280], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2310⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 296], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 2310⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 304], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 2310⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 328], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 2310⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 336], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 2310⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 352], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 2310⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 2310⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 552], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]⟩, 2310⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 560], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]⟩, 2310⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 584], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 9, 8, 11, 10]⟩, 2310⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 592], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 9, 8, 11, 10]⟩, 2310⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 608], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10]⟩, 2310⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2310]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2310) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 966) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 294) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 294) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 134) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 70) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexRight modelLeaf71Length (i := 38) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2310 := by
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

end Chunk2853

namespace Chunk2854

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 992]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 992], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2311⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 448], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 2311⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]⟩, 2311⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2311]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2311) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 967) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 295) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 295) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 135) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 71) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexRight modelLeaf71Length (i := 39) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2311 := by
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

end Chunk2854

namespace Chunk2855

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1000]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1000], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2312⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 1008], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2312⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 392], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 2312⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 400], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 2312⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 416], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 2312⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 448], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 2312⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 648], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 9, 8, 11, 10]⟩, 2312⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 656], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 9, 8, 11, 10]⟩, 2312⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 672], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 9, 8, 11, 10]⟩, 2312⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 9, 8, 11, 10]⟩, 2312⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2312]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2312) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 968) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 296) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 296) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 136) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 72) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexRight modelLeaf71Length (i := 40) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2312 := by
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

end Chunk2855

#print axioms Chunk2832.target_located
#print axioms Chunk2832.route_verified
#print axioms Chunk2833.target_located
#print axioms Chunk2833.route_verified
#print axioms Chunk2834.target_located
#print axioms Chunk2834.route_verified
#print axioms Chunk2835.target_located
#print axioms Chunk2835.route_verified
#print axioms Chunk2836.target_located
#print axioms Chunk2836.route_verified
#print axioms Chunk2837.target_located
#print axioms Chunk2837.route_verified
#print axioms Chunk2838.target_located
#print axioms Chunk2838.route_verified
#print axioms Chunk2839.target_located
#print axioms Chunk2839.route_verified
#print axioms Chunk2840.target_located
#print axioms Chunk2840.route_verified
#print axioms Chunk2841.target_located
#print axioms Chunk2841.route_verified
#print axioms Chunk2842.target_located
#print axioms Chunk2842.route_verified
#print axioms Chunk2843.target_located
#print axioms Chunk2843.route_verified
#print axioms Chunk2844.target_located
#print axioms Chunk2844.route_verified
#print axioms Chunk2845.target_located
#print axioms Chunk2845.route_verified
#print axioms Chunk2846.target_located
#print axioms Chunk2846.route_verified
#print axioms Chunk2847.target_located
#print axioms Chunk2847.route_verified
#print axioms Chunk2848.target_located
#print axioms Chunk2848.route_verified
#print axioms Chunk2849.target_located
#print axioms Chunk2849.route_verified
#print axioms Chunk2850.target_located
#print axioms Chunk2850.route_verified
#print axioms Chunk2851.target_located
#print axioms Chunk2851.route_verified
#print axioms Chunk2852.target_located
#print axioms Chunk2852.route_verified
#print axioms Chunk2853.target_located
#print axioms Chunk2853.route_verified
#print axioms Chunk2854.target_located
#print axioms Chunk2854.route_verified
#print axioms Chunk2855.target_located
#print axioms Chunk2855.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
