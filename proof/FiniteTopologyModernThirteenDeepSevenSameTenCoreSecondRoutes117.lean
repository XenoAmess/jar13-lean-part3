module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk2808

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 536]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2268⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2268⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2268⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2268⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 2268⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 528], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 2268⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2268]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2268) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 924) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 252) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 252) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 92) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexLeft modelLeaf70Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2268 := by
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

end Chunk2808

namespace Chunk2809

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 560]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 560], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2269⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 592], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2269⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 608], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2269⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 656], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2269⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 672], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 2269⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 704], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 2269⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 544], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 2269⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 576], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 2269⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 640], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 2269⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2269]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2269) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 925) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 253) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 253) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 93) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexLeft modelLeaf70Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2269 := by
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

end Chunk2809

namespace Chunk2810

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 568]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2270⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2270⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2270⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2270⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 680], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 2270⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 712], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 2270⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 2270⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 528], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 2270⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 544], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 2270⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2270]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2270) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 926) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 254) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 254) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 94) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexLeft modelLeaf70Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2270 := by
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

end Chunk2810

namespace Chunk2811

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 624]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 624], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2271⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 688], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2271⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 720], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2271⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 736], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2271⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 576], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 2271⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 640], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 2271⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2271]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2271) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 927) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 255) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 255) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 95) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexLeft modelLeaf70Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2271 := by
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

end Chunk2811

namespace Chunk2812

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 632]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2272⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2272⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 728], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2272⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 744], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2272⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 2272⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 528], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 2272⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 544], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 2272⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 576], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 2272⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2272]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2272) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 928) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 256) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 256) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 96) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 32) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2272 := by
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

end Chunk2812

namespace Chunk2813

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 752]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 752], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2273⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 640], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 2273⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2273]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2273) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 929) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 257) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 257) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 97) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 33) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2273 := by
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

end Chunk2813

namespace Chunk2814

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 760]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2274⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 2274⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 528], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 2274⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 544], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 2274⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 576], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 2274⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 640], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 2274⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2274]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2274) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 930) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 258) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 258) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 98) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 34) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2274 := by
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

end Chunk2814

namespace Chunk2815

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 768]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2275⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 264], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2275⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 272], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2275⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 288], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2275⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 320], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2275⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 384], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2275⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 2275⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 528], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 2275⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 544], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 2275⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 576], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 2275⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 640], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 2275⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2275]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2275) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 931) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 259) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 259) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 99) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 35) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2275 := by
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

end Chunk2815

namespace Chunk2816

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 776]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 776], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2276⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 264], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2276⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 2276⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2276]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2276) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 932) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 260) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 260) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 100) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 36) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2276 := by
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

end Chunk2816

namespace Chunk2817

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 784]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 784], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2277⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 800], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2277⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 832], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2277⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 896], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2277⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 272], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2277⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 288], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2277⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 320], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2277⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 384], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2277⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 528], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 2277⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 544], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 2277⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 576], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 2277⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 640], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 2277⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2277]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2277) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 933) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 261) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 261) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 101) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 37) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2277 := by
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

end Chunk2817

namespace Chunk2818

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 792]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2278⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 808], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2278⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 840], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2278⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 904], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2278⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 264], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2278⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 272], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2278⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 2278⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 528], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 2278⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2278]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2278) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 934) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 262) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 262) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 102) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 38) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2278 := by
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

end Chunk2818

namespace Chunk2819

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 816]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 816], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2279⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 848], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2279⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 864], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2279⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 912], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2279⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 928], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 2279⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 960], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 2279⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 288], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2279⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 320], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2279⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 384], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2279⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 544], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 2279⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 576], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 2279⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 640], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 2279⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2279]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2279) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 935) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 263) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 263) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 103) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 39) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2279 := by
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

end Chunk2819

namespace Chunk2820

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 824]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2280⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 856], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2280⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 872], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2280⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 920], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2280⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 936], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 2280⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 968], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 2280⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 264], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2280⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 272], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2280⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 288], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2280⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 2280⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 528], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 2280⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 544], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 2280⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2280]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2280) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 936) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 264) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 264) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 104) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 40) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2280 := by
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

end Chunk2820

namespace Chunk2821

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 880]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 880], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2281⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 944], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2281⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 976], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2281⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 992], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2281⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 320], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2281⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 384], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2281⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 576], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 2281⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 640], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 2281⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2281]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2281) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 937) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 265) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 265) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 105) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 41) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2281 := by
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

end Chunk2821

namespace Chunk2822

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 888]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2282⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 952], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2282⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 984], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2282⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1000], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2282⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 264], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2282⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 272], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2282⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 288], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2282⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 320], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2282⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 2282⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 528], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 2282⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 544], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 2282⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 576], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 2282⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2282]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2282) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 938) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 266) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 266) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 106) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 42) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2282 := by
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

end Chunk2822

namespace Chunk2823

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1008]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 1008], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2283⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 384], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2283⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 640], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 2283⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2283]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2283) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 939) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 267) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 267) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 107) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 43) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2283 := by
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

end Chunk2823

namespace Chunk2824

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 280]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2284⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2284]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2284) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 940) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 268) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 268) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 108) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 44) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2284 := by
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

end Chunk2824

namespace Chunk2825

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 296]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 296], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2285⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 304], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2285⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 328], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2285⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 336], ⟨#v[0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11]⟩, 2285⟩, #v[0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 392], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2285⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 400], ⟨#v[0, 1, 2, 4, 3, 6, 7, 5, 8, 9, 10, 11]⟩, 2285⟩, #v[0, 1, 2, 4, 3, 7, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2285]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2285) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 941) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 269) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 269) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 109) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 45) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2285 := by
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

end Chunk2825

namespace Chunk2826

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 312]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 312], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2286⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 344], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2286⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 408], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2286⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 280], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2286⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 296], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 2286⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 304], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 2286⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2286]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2286) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 942) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 270) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 270) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 110) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 46) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2286 := by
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

end Chunk2826

namespace Chunk2827

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 352]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 352], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2287⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 416], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2287⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 448], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2287⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2287]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2287) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 943) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 271) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 271) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 111) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 47) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2287 := by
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

end Chunk2827

namespace Chunk2828

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 360]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 360], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2288⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 368], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2288⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 424], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2288⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 432], ⟨#v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]⟩, 2288⟩, #v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 456], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2288⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 464], ⟨#v[0, 1, 2, 4, 3, 7, 5, 6, 8, 9, 10, 11]⟩, 2288⟩, #v[0, 1, 2, 4, 3, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 328], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 2288⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 336], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 2288⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 352], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 2288⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 392], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 2288⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 400], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 2288⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 416], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 2288⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2288]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2288) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 944) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 272) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 272) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 112) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 48) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2288 := by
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

end Chunk2828

namespace Chunk2829

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 376]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2289⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 440], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2289⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 472], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2289⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 280], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2289⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 296], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 2289⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 304], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 2289⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 328], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 2289⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 336], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 2289⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 352], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 2289⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2289]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2289) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 945) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 273) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 273) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 113) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 49) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2289 := by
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

end Chunk2829

namespace Chunk2830

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 480]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 480], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2290⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 448], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 2290⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2290]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2290) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 946) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 274) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 274) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 114) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 50) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2290 := by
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

end Chunk2830

namespace Chunk2831

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 488]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 488], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2291⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 496], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2291⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 392], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 2291⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 400], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 2291⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 416], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 2291⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 448], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 2291⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2291]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2291) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 947) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 275) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 275) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 115) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexRight modelLeaf70Length (i := 51) (by decide)]
  unfold modelSplit71_73
  rw [modelIndexLeft modelLeaf71Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2291 := by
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

end Chunk2831

#print axioms Chunk2808.target_located
#print axioms Chunk2808.route_verified
#print axioms Chunk2809.target_located
#print axioms Chunk2809.route_verified
#print axioms Chunk2810.target_located
#print axioms Chunk2810.route_verified
#print axioms Chunk2811.target_located
#print axioms Chunk2811.route_verified
#print axioms Chunk2812.target_located
#print axioms Chunk2812.route_verified
#print axioms Chunk2813.target_located
#print axioms Chunk2813.route_verified
#print axioms Chunk2814.target_located
#print axioms Chunk2814.route_verified
#print axioms Chunk2815.target_located
#print axioms Chunk2815.route_verified
#print axioms Chunk2816.target_located
#print axioms Chunk2816.route_verified
#print axioms Chunk2817.target_located
#print axioms Chunk2817.route_verified
#print axioms Chunk2818.target_located
#print axioms Chunk2818.route_verified
#print axioms Chunk2819.target_located
#print axioms Chunk2819.route_verified
#print axioms Chunk2820.target_located
#print axioms Chunk2820.route_verified
#print axioms Chunk2821.target_located
#print axioms Chunk2821.route_verified
#print axioms Chunk2822.target_located
#print axioms Chunk2822.route_verified
#print axioms Chunk2823.target_located
#print axioms Chunk2823.route_verified
#print axioms Chunk2824.target_located
#print axioms Chunk2824.route_verified
#print axioms Chunk2825.target_located
#print axioms Chunk2825.route_verified
#print axioms Chunk2826.target_located
#print axioms Chunk2826.route_verified
#print axioms Chunk2827.target_located
#print axioms Chunk2827.route_verified
#print axioms Chunk2828.target_located
#print axioms Chunk2828.route_verified
#print axioms Chunk2829.target_located
#print axioms Chunk2829.route_verified
#print axioms Chunk2830.target_located
#print axioms Chunk2830.route_verified
#print axioms Chunk2831.target_located
#print axioms Chunk2831.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
