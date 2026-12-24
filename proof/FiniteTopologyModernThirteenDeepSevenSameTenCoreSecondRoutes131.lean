module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk3144

def targetRow : Rows := [3064, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 880]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 880], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2582⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 944], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2582⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 976], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2582⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 992], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2582⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3064, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2582⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2582⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2582]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2582) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1238) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 566) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 246) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 86) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 86) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexRight modelLeaf79Length (i := 54) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2582 := by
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

end Chunk3144

namespace Chunk3145

def targetRow : Rows := [3064, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 888]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2583⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 952], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2583⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 984], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2583⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1000], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2583⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3064, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 888, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2583⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 888, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2583⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 888, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2583⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 888, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2583⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2583]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2583) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1239) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 567) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 247) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 87) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 87) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexRight modelLeaf79Length (i := 55) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2583 := by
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

end Chunk3145

namespace Chunk3146

def targetRow : Rows := [3064, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1008]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1008], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2584⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 888, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2584⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2584]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2584) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1240) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 568) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 248) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 88) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 88) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexRight modelLeaf79Length (i := 56) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2584 := by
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

end Chunk3146

namespace Chunk3147

def targetRow : Rows := [3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2585⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 0, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2585⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2585⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2585⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2585⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2585⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2585⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2585]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2585) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1241) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 569) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 249) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 89) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 89) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexRight modelLeaf79Length (i := 57) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2585 := by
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

end Chunk3147

namespace Chunk3148

def targetRow : Rows := [3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2586⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2586⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2586]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2586) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1242) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 570) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 250) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 90) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 90) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexRight modelLeaf79Length (i := 58) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2586 := by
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

end Chunk3148

namespace Chunk3149

def targetRow : Rows := [3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2587⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2587⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2587⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2587⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 2587⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2587⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2587⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2587⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2587⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2587⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2587]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2587) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1243) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 571) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 251) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 91) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 91) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexRight modelLeaf79Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2587 := by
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

end Chunk3149

namespace Chunk3150

def targetRow : Rows := [3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2588⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2588⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2588⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2588⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 264], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 2588⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 24, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2588⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 24, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2588⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2588]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2588) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1244) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 572) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 252) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 92) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 92) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexRight modelLeaf79Length (i := 60) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2588 := by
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

end Chunk3150

namespace Chunk3151

def targetRow : Rows := [3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 48], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2589⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 80], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2589⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 96], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2589⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 144], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2589⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 160], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 2589⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 192], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 2589⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 272], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2589⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 288], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 2589⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 320], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 2589⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 384], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 2589⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 24, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2589⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 24, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2589⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 24, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2589⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 24, 256], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2589⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2589]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2589) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1245) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 573) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 253) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 93) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 93) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexRight modelLeaf79Length (i := 61) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2589 := by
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

end Chunk3151

namespace Chunk3152

def targetRow : Rows := [3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2590⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2590⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2590⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2590⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 2590⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 2590⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 280], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2590⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 296], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 2590⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 328], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 2590⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 392], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 2590⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 56, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2590⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 56, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2590⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 56, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2590⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2590]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2590) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1246) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 574) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 254) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 94) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 94) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexRight modelLeaf79Length (i := 62) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2590 := by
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

end Chunk3152

namespace Chunk3153

def targetRow : Rows := [3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 112], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2591⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 176], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2591⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 208], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2591⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 224], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2591⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 304], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2591⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 336], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 2591⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 352], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 2591⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 400], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 2591⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 416], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 2591⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 448], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 2591⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 56, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2591⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 56, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2591⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 56, 256], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2591⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2591]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2591) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1247) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 575) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 255) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 95) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 95) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexRight modelLeaf79Length (i := 63) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2591 := by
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

end Chunk3153

namespace Chunk3154

def targetRow : Rows := [3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2592⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2592⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2592⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2592⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 312], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2592⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 344], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 2592⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 360], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 2592⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 408], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 2592⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 424], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 2592⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 456], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 2592⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 120, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2592⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 120, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2592⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 120, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2592⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 120, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2592⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2592]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2592) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1248) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 576) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 256) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 96) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2592 := by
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

end Chunk3154

namespace Chunk3155

def targetRow : Rows := [3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 240], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2593⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 368], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2593⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 432], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2593⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 464], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2593⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 480], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 2593⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 120, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2593⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 120, 256], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2593⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2593]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2593) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1249) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 577) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 257) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 97) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2593 := by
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

end Chunk3155

namespace Chunk3156

def targetRow : Rows := [3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2594⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2594⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 440], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2594⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 472], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2594⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 488], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 2594⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 248, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2594⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 248, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2594⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 248, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2594⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 248, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2594⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 248, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2594⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2594]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2594) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1250) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 578) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 258) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 98) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2594 := by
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

end Chunk3156

namespace Chunk3157

def targetRow : Rows := [3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 496]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 496], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2595⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 248, 256], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2595⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2595]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2595) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1251) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 579) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 259) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 99) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2595 := by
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

end Chunk3157

namespace Chunk3158

def targetRow : Rows := [3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 504]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2596⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 504, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2596⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 504, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2596⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 504, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2596⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 504, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2596⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 504, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2596⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 504, 256], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2596⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2596]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2596) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1252) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 580) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 260) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 100) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2596 := by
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

end Chunk3158

namespace Chunk3159

def targetRow : Rows := [3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2597⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2597⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2597⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2597⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2597⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2597⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 256], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2597⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2597]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2597) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1253) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 581) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 261) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 101) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2597 := by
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

end Chunk3159

namespace Chunk3160

def targetRow : Rows := [3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 520]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2598⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 520, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2598⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2598]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2598) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1254) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 582) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 262) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 102) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2598 := by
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

end Chunk3160

namespace Chunk3161

def targetRow : Rows := [3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 528]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 528], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2599⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 544], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2599⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 576], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2599⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 640], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2599⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 768], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 2599⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 520, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2599⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 520, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2599⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 520, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2599⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 520, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2599⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 520, 256], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2599⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2599]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2599) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1255) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 583) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 263) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 103) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2599 := by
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

end Chunk3161

namespace Chunk3162

def targetRow : Rows := [3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 536]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2600⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2600⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2600⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2600⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 776], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 2600⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2600⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2600⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2600]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2600) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1256) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 584) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 264) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 104) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2600 := by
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

end Chunk3162

namespace Chunk3163

def targetRow : Rows := [3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 560]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 560], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2601⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 592], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2601⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 608], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2601⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 656], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2601⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 672], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 2601⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 704], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 2601⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 784], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2601⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 800], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 2601⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 832], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 2601⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 896], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 2601⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2601⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2601⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2601⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 256], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2601⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2601]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2601) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1257) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 585) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 265) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 105) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2601 := by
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

end Chunk3163

namespace Chunk3164

def targetRow : Rows := [3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 568]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2602⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2602⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2602⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2602⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 680], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 2602⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 712], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 2602⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 792], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2602⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 808], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 2602⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 840], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 2602⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 904], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 2602⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2602⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2602⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2602⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2602]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2602) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1258) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 586) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 266) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 106) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2602 := by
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

end Chunk3164

namespace Chunk3165

def targetRow : Rows := [3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 624]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 624], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2603⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 688], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2603⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 720], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2603⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 736], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2603⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 816], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2603⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 848], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 2603⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 864], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 2603⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 912], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 2603⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 928], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 2603⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 960], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 2603⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2603⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2603⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 256], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2603⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2603]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2603) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1259) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 587) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 267) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 107) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2603 := by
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

end Chunk3165

namespace Chunk3166

def targetRow : Rows := [3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 632]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2604⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2604⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 728], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2604⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 744], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2604⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 824], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2604⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 856], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 2604⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 872], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 2604⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 920], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 2604⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 936], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 2604⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 968], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 2604⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 632, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2604⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 632, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2604⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 632, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2604⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 632, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2604⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2604]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2604) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1260) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 588) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 268) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 108) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2604 := by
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

end Chunk3166

namespace Chunk3167

def targetRow : Rows := [3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 752]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 752], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2605⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 880], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2605⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 944], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2605⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 976], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2605⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 992], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 2605⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 632, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2605⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 632, 256], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2605⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2605]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2605) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1261) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 589) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 269) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 109) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2605 := by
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

end Chunk3167

#print axioms Chunk3144.target_located
#print axioms Chunk3144.route_verified
#print axioms Chunk3145.target_located
#print axioms Chunk3145.route_verified
#print axioms Chunk3146.target_located
#print axioms Chunk3146.route_verified
#print axioms Chunk3147.target_located
#print axioms Chunk3147.route_verified
#print axioms Chunk3148.target_located
#print axioms Chunk3148.route_verified
#print axioms Chunk3149.target_located
#print axioms Chunk3149.route_verified
#print axioms Chunk3150.target_located
#print axioms Chunk3150.route_verified
#print axioms Chunk3151.target_located
#print axioms Chunk3151.route_verified
#print axioms Chunk3152.target_located
#print axioms Chunk3152.route_verified
#print axioms Chunk3153.target_located
#print axioms Chunk3153.route_verified
#print axioms Chunk3154.target_located
#print axioms Chunk3154.route_verified
#print axioms Chunk3155.target_located
#print axioms Chunk3155.route_verified
#print axioms Chunk3156.target_located
#print axioms Chunk3156.route_verified
#print axioms Chunk3157.target_located
#print axioms Chunk3157.route_verified
#print axioms Chunk3158.target_located
#print axioms Chunk3158.route_verified
#print axioms Chunk3159.target_located
#print axioms Chunk3159.route_verified
#print axioms Chunk3160.target_located
#print axioms Chunk3160.route_verified
#print axioms Chunk3161.target_located
#print axioms Chunk3161.route_verified
#print axioms Chunk3162.target_located
#print axioms Chunk3162.route_verified
#print axioms Chunk3163.target_located
#print axioms Chunk3163.route_verified
#print axioms Chunk3164.target_located
#print axioms Chunk3164.route_verified
#print axioms Chunk3165.target_located
#print axioms Chunk3165.route_verified
#print axioms Chunk3166.target_located
#print axioms Chunk3166.route_verified
#print axioms Chunk3167.target_located
#print axioms Chunk3167.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
