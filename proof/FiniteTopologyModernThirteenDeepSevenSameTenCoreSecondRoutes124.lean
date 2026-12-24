module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk2976

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 224]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 224], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2427⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 352], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2427⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 416], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2427⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 448], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2427⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 192], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 2427⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 320], ⟨#v[1, 0, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 2427⟩, #v[1, 0, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 384], ⟨#v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 2427⟩, #v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2427]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2427) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1083) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 411) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexLeft modelSplit73_78Length (i := 91) (by decide)]
  unfold modelSplit73_78
  rw [modelIndexRight modelSplit73_75Length (i := 91) (by decide)]
  unfold modelSplit75_78
  rw [modelIndexLeft modelLeaf75Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2427 := by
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

end Chunk2976

namespace Chunk2977

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 232]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 232], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2428⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 240], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2428⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 360], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2428⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 368], ⟨#v[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 11]⟩, 2428⟩, #v[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 424], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2428⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 432], ⟨#v[0, 1, 2, 4, 3, 5, 8, 6, 7, 9, 10, 11]⟩, 2428⟩, #v[0, 1, 2, 4, 3, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 456], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2428⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 464], ⟨#v[0, 1, 2, 4, 3, 8, 5, 6, 7, 9, 10, 11]⟩, 2428⟩, #v[0, 1, 2, 4, 3, 6, 7, 8, 5, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 136], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 2428⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 144], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 2428⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 160], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 2428⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 192], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 2428⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 264], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 2428⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 272], ⟨#v[1, 0, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 2428⟩, #v[1, 0, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 288], ⟨#v[1, 0, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 2428⟩, #v[1, 0, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 320], ⟨#v[1, 0, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 2428⟩, #v[1, 0, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2428]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2428) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1084) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 412) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexLeft modelSplit73_78Length (i := 92) (by decide)]
  unfold modelSplit73_78
  rw [modelIndexRight modelSplit73_75Length (i := 92) (by decide)]
  unfold modelSplit75_78
  rw [modelIndexLeft modelLeaf75Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2428 := by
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

end Chunk2977

namespace Chunk2978

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2429⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2429⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 440], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2429⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 472], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2429⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 248, 24], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2429⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 248, 40], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 2429⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 248, 48], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 2429⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 248, 72], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 2429⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 248, 80], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 2429⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 248, 96], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 2429⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 248, 136], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 2429⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 248, 144], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 2429⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 248, 160], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 2429⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 248, 192], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 2429⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2429]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2429) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1085) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 413) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexLeft modelSplit73_78Length (i := 93) (by decide)]
  unfold modelSplit73_78
  rw [modelIndexRight modelSplit73_75Length (i := 93) (by decide)]
  unfold modelSplit75_78
  rw [modelIndexLeft modelLeaf75Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2429 := by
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

end Chunk2978

namespace Chunk2979

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 480]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 480], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2430⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 384], ⟨#v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 2430⟩, #v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2430]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2430) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1086) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 414) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexLeft modelSplit73_78Length (i := 94) (by decide)]
  unfold modelSplit73_78
  rw [modelIndexRight modelSplit73_75Length (i := 94) (by decide)]
  unfold modelSplit75_78
  rw [modelIndexLeft modelLeaf75Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2430 := by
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

end Chunk2979

namespace Chunk2980

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 488]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 488], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2431⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 496], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2431⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 248, 264], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 2431⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 248, 272], ⟨#v[1, 0, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 2431⟩, #v[1, 0, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 248, 288], ⟨#v[1, 0, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 2431⟩, #v[1, 0, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 248, 320], ⟨#v[1, 0, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 2431⟩, #v[1, 0, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 248, 384], ⟨#v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 2431⟩, #v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2431]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2431) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1087) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 415) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexLeft modelSplit73_78Length (i := 95) (by decide)]
  unfold modelSplit73_78
  rw [modelIndexRight modelSplit73_75Length (i := 95) (by decide)]
  unfold modelSplit75_78
  rw [modelIndexLeft modelLeaf75Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2431 := by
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

end Chunk2980

namespace Chunk2981

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 504]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2432⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 504, 24], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2432⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 504, 40], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 2432⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 504, 48], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 2432⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 504, 72], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 2432⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 504, 80], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 2432⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 504, 96], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 2432⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 504, 136], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 2432⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 504, 144], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 2432⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 504, 160], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 2432⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 504, 192], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 2432⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 504, 264], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 2432⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 504, 272], ⟨#v[1, 0, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 2432⟩, #v[1, 0, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 504, 288], ⟨#v[1, 0, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 2432⟩, #v[1, 0, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 504, 320], ⟨#v[1, 0, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 2432⟩, #v[1, 0, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 504, 384], ⟨#v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 2432⟩, #v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2432]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2432) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1088) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 416) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexLeft modelSplit73_78Length (i := 96) (by decide)]
  unfold modelSplit73_78
  rw [modelIndexRight modelSplit73_75Length (i := 96) (by decide)]
  unfold modelSplit75_78
  rw [modelIndexRight modelLeaf75Length (i := 32) (by decide)]
  unfold modelSplit76_78
  rw [modelIndexLeft modelLeaf76Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2432 := by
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

end Chunk2981

namespace Chunk2982

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2433⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 24], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2433⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 40], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 2433⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 48], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 2433⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 72], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 2433⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 80], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 2433⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 96], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 2433⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 136], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 2433⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 144], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 2433⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 160], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 2433⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 192], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 2433⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 264], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 2433⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 272], ⟨#v[1, 0, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 2433⟩, #v[1, 0, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 288], ⟨#v[1, 0, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 2433⟩, #v[1, 0, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 320], ⟨#v[1, 0, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 2433⟩, #v[1, 0, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 384], ⟨#v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 2433⟩, #v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2433]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2433) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1089) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 417) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexLeft modelSplit73_78Length (i := 97) (by decide)]
  unfold modelSplit73_78
  rw [modelIndexRight modelSplit73_75Length (i := 97) (by decide)]
  unfold modelSplit75_78
  rw [modelIndexRight modelLeaf75Length (i := 33) (by decide)]
  unfold modelSplit76_78
  rw [modelIndexLeft modelLeaf76Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2433 := by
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

end Chunk2982

namespace Chunk2983

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 520]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2434⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2434⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 24], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2434⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 40], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 2434⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 72], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 2434⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 136], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 2434⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 264], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 2434⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2434]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2434) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1090) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 418) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexLeft modelSplit73_78Length (i := 98) (by decide)]
  unfold modelSplit73_78
  rw [modelIndexRight modelSplit73_75Length (i := 98) (by decide)]
  unfold modelSplit75_78
  rw [modelIndexRight modelLeaf75Length (i := 34) (by decide)]
  unfold modelSplit76_78
  rw [modelIndexLeft modelLeaf76Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2434 := by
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

end Chunk2983

namespace Chunk2984

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 536]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2435⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 24], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2435⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2435]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2435) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1091) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 419) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexLeft modelSplit73_78Length (i := 99) (by decide)]
  unfold modelSplit73_78
  rw [modelIndexRight modelSplit73_75Length (i := 99) (by decide)]
  unfold modelSplit75_78
  rw [modelIndexRight modelLeaf75Length (i := 35) (by decide)]
  unfold modelSplit76_78
  rw [modelIndexLeft modelLeaf76Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2435 := by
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

end Chunk2984

namespace Chunk2985

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 544]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 544], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2436⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 576], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2436⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 640], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2436⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 768], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2436⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 48], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 2436⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 80], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 2436⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 96], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 2436⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 144], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 2436⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 160], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 2436⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 192], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 2436⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 272], ⟨#v[1, 0, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 2436⟩, #v[1, 0, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 288], ⟨#v[1, 0, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 2436⟩, #v[1, 0, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 320], ⟨#v[1, 0, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 2436⟩, #v[1, 0, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 384], ⟨#v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 2436⟩, #v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2436]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2436) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1092) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 420) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexLeft modelSplit73_78Length (i := 100) (by decide)]
  unfold modelSplit73_78
  rw [modelIndexRight modelSplit73_75Length (i := 100) (by decide)]
  unfold modelSplit75_78
  rw [modelIndexRight modelLeaf75Length (i := 36) (by decide)]
  unfold modelSplit76_78
  rw [modelIndexLeft modelLeaf76Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2436 := by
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

end Chunk2985

namespace Chunk2986

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 552]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 552], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2437⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 560], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2437⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 584], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2437⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 592], ⟨#v[0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11]⟩, 2437⟩, #v[0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 648], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2437⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 656], ⟨#v[0, 1, 2, 4, 3, 6, 7, 5, 8, 9, 10, 11]⟩, 2437⟩, #v[0, 1, 2, 4, 3, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 776], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2437⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 784], ⟨#v[0, 1, 2, 4, 3, 6, 7, 8, 5, 9, 10, 11]⟩, 2437⟩, #v[0, 1, 2, 4, 3, 8, 5, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 40], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 2437⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 48], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 2437⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 72], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 2437⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 80], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 2437⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 136], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 2437⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 144], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 2437⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 264], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 2437⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 272], ⟨#v[1, 0, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 2437⟩, #v[1, 0, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2437]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2437) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1093) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 421) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexLeft modelSplit73_78Length (i := 101) (by decide)]
  unfold modelSplit73_78
  rw [modelIndexRight modelSplit73_75Length (i := 101) (by decide)]
  unfold modelSplit75_78
  rw [modelIndexRight modelLeaf75Length (i := 37) (by decide)]
  unfold modelSplit76_78
  rw [modelIndexLeft modelLeaf76Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2437 := by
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

end Chunk2986

namespace Chunk2987

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 568]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2438⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2438⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2438⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 792], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2438⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 24], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2438⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 40], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 2438⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 48], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 2438⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2438]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2438) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1094) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 422) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexLeft modelSplit73_78Length (i := 102) (by decide)]
  unfold modelSplit73_78
  rw [modelIndexRight modelSplit73_75Length (i := 102) (by decide)]
  unfold modelSplit75_78
  rw [modelIndexRight modelLeaf75Length (i := 38) (by decide)]
  unfold modelSplit76_78
  rw [modelIndexLeft modelLeaf76Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2438 := by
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

end Chunk2987

namespace Chunk2988

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 608]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 608], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2439⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 672], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2439⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 704], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2439⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 800], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2439⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 832], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 2439⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 896], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 2439⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 96], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 2439⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 160], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 2439⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 192], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 2439⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 288], ⟨#v[1, 0, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 2439⟩, #v[1, 0, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 320], ⟨#v[1, 0, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 2439⟩, #v[1, 0, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 384], ⟨#v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 2439⟩, #v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2439]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2439) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1095) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 423) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexLeft modelSplit73_78Length (i := 103) (by decide)]
  unfold modelSplit73_78
  rw [modelIndexRight modelSplit73_75Length (i := 103) (by decide)]
  unfold modelSplit75_78
  rw [modelIndexRight modelLeaf75Length (i := 39) (by decide)]
  unfold modelSplit76_78
  rw [modelIndexLeft modelLeaf76Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2439 := by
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

end Chunk2988

namespace Chunk2989

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 616]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 616], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2440⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 624], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2440⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 680], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2440⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 688], ⟨#v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]⟩, 2440⟩, #v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 712], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2440⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 720], ⟨#v[0, 1, 2, 4, 3, 7, 5, 6, 8, 9, 10, 11]⟩, 2440⟩, #v[0, 1, 2, 4, 3, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 808], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2440⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 816], ⟨#v[0, 1, 2, 4, 3, 5, 7, 8, 6, 9, 10, 11]⟩, 2440⟩, #v[0, 1, 2, 4, 3, 5, 8, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 840], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 2440⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 848], ⟨#v[0, 1, 2, 4, 3, 7, 5, 8, 6, 9, 10, 11]⟩, 2440⟩, #v[0, 1, 2, 4, 3, 6, 8, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 904], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 2440⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 912], ⟨#v[0, 1, 2, 4, 3, 7, 8, 5, 6, 9, 10, 11]⟩, 2440⟩, #v[0, 1, 2, 4, 3, 7, 8, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 72], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 2440⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 80], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 2440⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 96], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 2440⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 136], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 2440⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2440]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2440) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1096) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 424) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexLeft modelSplit73_78Length (i := 104) (by decide)]
  unfold modelSplit73_78
  rw [modelIndexRight modelSplit73_75Length (i := 104) (by decide)]
  unfold modelSplit75_78
  rw [modelIndexRight modelLeaf75Length (i := 40) (by decide)]
  unfold modelSplit76_78
  rw [modelIndexLeft modelLeaf76Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2440 := by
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

end Chunk2989

namespace Chunk2990

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 616]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 144], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 2440⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 160], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 2440⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 264], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 2440⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 272], ⟨#v[1, 0, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 2440⟩, #v[1, 0, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 288], ⟨#v[1, 0, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 2440⟩, #v[1, 0, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2440]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2440) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1096) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 424) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexLeft modelSplit73_78Length (i := 104) (by decide)]
  unfold modelSplit73_78
  rw [modelIndexRight modelSplit73_75Length (i := 104) (by decide)]
  unfold modelSplit75_78
  rw [modelIndexRight modelLeaf75Length (i := 40) (by decide)]
  unfold modelSplit76_78
  rw [modelIndexLeft modelLeaf76Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2440 := by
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

end Chunk2990

namespace Chunk2991

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 632]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2441⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2441⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 728], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2441⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 824], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2441⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 856], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 2441⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 920], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 2441⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 24], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2441⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 40], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 2441⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 48], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 2441⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 72], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 2441⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 80], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 2441⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 96], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 2441⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2441]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2441) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1097) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 425) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexLeft modelSplit73_78Length (i := 105) (by decide)]
  unfold modelSplit73_78
  rw [modelIndexRight modelSplit73_75Length (i := 105) (by decide)]
  unfold modelSplit75_78
  rw [modelIndexRight modelLeaf75Length (i := 41) (by decide)]
  unfold modelSplit76_78
  rw [modelIndexLeft modelLeaf76Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2441 := by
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

end Chunk2991

namespace Chunk2992

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 736]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 736], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2442⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 864], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2442⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 928], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2442⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 960], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2442⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 192], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 2442⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 320], ⟨#v[1, 0, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 2442⟩, #v[1, 0, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 384], ⟨#v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 2442⟩, #v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2442]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2442) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1098) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 426) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexLeft modelSplit73_78Length (i := 106) (by decide)]
  unfold modelSplit73_78
  rw [modelIndexRight modelSplit73_75Length (i := 106) (by decide)]
  unfold modelSplit75_78
  rw [modelIndexRight modelLeaf75Length (i := 42) (by decide)]
  unfold modelSplit76_78
  rw [modelIndexLeft modelLeaf76Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2442 := by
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

end Chunk2992

namespace Chunk2993

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 744]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 744], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2443⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 752], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2443⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 872], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2443⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 880], ⟨#v[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 11]⟩, 2443⟩, #v[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 936], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2443⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 944], ⟨#v[0, 1, 2, 4, 3, 5, 8, 6, 7, 9, 10, 11]⟩, 2443⟩, #v[0, 1, 2, 4, 3, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 968], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2443⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 976], ⟨#v[0, 1, 2, 4, 3, 8, 5, 6, 7, 9, 10, 11]⟩, 2443⟩, #v[0, 1, 2, 4, 3, 6, 7, 8, 5, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 136], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 2443⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 144], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 2443⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 160], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 2443⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 192], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 2443⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 264], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 2443⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 272], ⟨#v[1, 0, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 2443⟩, #v[1, 0, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 288], ⟨#v[1, 0, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 2443⟩, #v[1, 0, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 320], ⟨#v[1, 0, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 2443⟩, #v[1, 0, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2443]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2443) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1099) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 427) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexLeft modelSplit73_78Length (i := 107) (by decide)]
  unfold modelSplit73_78
  rw [modelIndexRight modelSplit73_75Length (i := 107) (by decide)]
  unfold modelSplit75_78
  rw [modelIndexRight modelLeaf75Length (i := 43) (by decide)]
  unfold modelSplit76_78
  rw [modelIndexLeft modelLeaf76Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2443 := by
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

end Chunk2993

namespace Chunk2994

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 760]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2444⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2444⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 952], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2444⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 984], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2444⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 24], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2444⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 40], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 2444⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 48], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 2444⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 72], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 2444⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 80], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 2444⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 96], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 2444⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 136], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 2444⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 144], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 2444⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 160], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 2444⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 192], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 2444⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2444]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2444) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1100) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 428) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexLeft modelSplit73_78Length (i := 108) (by decide)]
  unfold modelSplit73_78
  rw [modelIndexRight modelSplit73_75Length (i := 108) (by decide)]
  unfold modelSplit75_78
  rw [modelIndexRight modelLeaf75Length (i := 44) (by decide)]
  unfold modelSplit76_78
  rw [modelIndexLeft modelLeaf76Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2444 := by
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

end Chunk2994

namespace Chunk2995

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 992]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 992], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2445⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 384], ⟨#v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 2445⟩, #v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2445]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2445) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1101) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 429) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexLeft modelSplit73_78Length (i := 109) (by decide)]
  unfold modelSplit73_78
  rw [modelIndexRight modelSplit73_75Length (i := 109) (by decide)]
  unfold modelSplit75_78
  rw [modelIndexRight modelLeaf75Length (i := 45) (by decide)]
  unfold modelSplit76_78
  rw [modelIndexLeft modelLeaf76Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2445 := by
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

end Chunk2995

namespace Chunk2996

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 1000]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 1000], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2446⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 24, 1008], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2446⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 264], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 2446⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 272], ⟨#v[1, 0, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 2446⟩, #v[1, 0, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 288], ⟨#v[1, 0, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 2446⟩, #v[1, 0, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 320], ⟨#v[1, 0, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 2446⟩, #v[1, 0, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 384], ⟨#v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 2446⟩, #v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2446]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2446) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1102) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 430) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexLeft modelSplit73_78Length (i := 110) (by decide)]
  unfold modelSplit73_78
  rw [modelIndexRight modelSplit73_75Length (i := 110) (by decide)]
  unfold modelSplit75_78
  rw [modelIndexRight modelLeaf75Length (i := 46) (by decide)]
  unfold modelSplit76_78
  rw [modelIndexLeft modelLeaf76Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2446 := by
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

end Chunk2996

namespace Chunk2997

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2447⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2447]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2447) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1103) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 431) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexLeft modelSplit73_78Length (i := 111) (by decide)]
  unfold modelSplit73_78
  rw [modelIndexRight modelSplit73_75Length (i := 111) (by decide)]
  unfold modelSplit75_78
  rw [modelIndexRight modelLeaf75Length (i := 47) (by decide)]
  unfold modelSplit76_78
  rw [modelIndexLeft modelLeaf76Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2447 := by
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

end Chunk2997

namespace Chunk2998

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 88]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 88], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2448⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 104], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2448⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 112], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 2448⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 152], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2448⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 168], ⟨#v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 2448⟩, #v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 176], ⟨#v[0, 1, 2, 5, 3, 4, 7, 6, 8, 9, 10, 11]⟩, 2448⟩, #v[0, 1, 2, 4, 5, 3, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 280], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2448⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 296], ⟨#v[0, 1, 2, 3, 5, 4, 7, 8, 6, 9, 10, 11]⟩, 2448⟩, #v[0, 1, 2, 3, 5, 4, 8, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 304], ⟨#v[0, 1, 2, 5, 3, 4, 7, 8, 6, 9, 10, 11]⟩, 2448⟩, #v[0, 1, 2, 4, 5, 3, 8, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2448]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2448) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1104) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 432) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexLeft modelSplit73_78Length (i := 112) (by decide)]
  unfold modelSplit73_78
  rw [modelIndexRight modelSplit73_75Length (i := 112) (by decide)]
  unfold modelSplit75_78
  rw [modelIndexRight modelLeaf75Length (i := 48) (by decide)]
  unfold modelSplit76_78
  rw [modelIndexLeft modelLeaf76Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2448 := by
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

end Chunk2998

namespace Chunk2999

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2449⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2449⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 56, 312], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2449⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 56], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2449⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 88], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 2449⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 104], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 2449⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 120, 112], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 2449⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2449]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2449) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1105) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 433) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexLeft modelSplit73_78Length (i := 113) (by decide)]
  unfold modelSplit73_78
  rw [modelIndexRight modelSplit73_75Length (i := 113) (by decide)]
  unfold modelSplit75_78
  rw [modelIndexRight modelLeaf75Length (i := 49) (by decide)]
  unfold modelSplit76_78
  rw [modelIndexLeft modelLeaf76Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2449 := by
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

end Chunk2999

#print axioms Chunk2976.target_located
#print axioms Chunk2976.route_verified
#print axioms Chunk2977.target_located
#print axioms Chunk2977.route_verified
#print axioms Chunk2978.target_located
#print axioms Chunk2978.route_verified
#print axioms Chunk2979.target_located
#print axioms Chunk2979.route_verified
#print axioms Chunk2980.target_located
#print axioms Chunk2980.route_verified
#print axioms Chunk2981.target_located
#print axioms Chunk2981.route_verified
#print axioms Chunk2982.target_located
#print axioms Chunk2982.route_verified
#print axioms Chunk2983.target_located
#print axioms Chunk2983.route_verified
#print axioms Chunk2984.target_located
#print axioms Chunk2984.route_verified
#print axioms Chunk2985.target_located
#print axioms Chunk2985.route_verified
#print axioms Chunk2986.target_located
#print axioms Chunk2986.route_verified
#print axioms Chunk2987.target_located
#print axioms Chunk2987.route_verified
#print axioms Chunk2988.target_located
#print axioms Chunk2988.route_verified
#print axioms Chunk2989.target_located
#print axioms Chunk2989.route_verified
#print axioms Chunk2990.target_located
#print axioms Chunk2990.route_verified
#print axioms Chunk2991.target_located
#print axioms Chunk2991.route_verified
#print axioms Chunk2992.target_located
#print axioms Chunk2992.route_verified
#print axioms Chunk2993.target_located
#print axioms Chunk2993.route_verified
#print axioms Chunk2994.target_located
#print axioms Chunk2994.route_verified
#print axioms Chunk2995.target_located
#print axioms Chunk2995.route_verified
#print axioms Chunk2996.target_located
#print axioms Chunk2996.route_verified
#print axioms Chunk2997.target_located
#print axioms Chunk2997.route_verified
#print axioms Chunk2998.target_located
#print axioms Chunk2998.route_verified
#print axioms Chunk2999.target_located
#print axioms Chunk2999.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
