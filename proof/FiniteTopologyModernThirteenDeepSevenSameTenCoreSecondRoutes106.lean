module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk2544

def targetRow : Rows := [2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 888]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2035⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 952], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2035⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 984], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2035⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1000], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2035⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 888, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2035⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 888, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2035⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 888, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2035⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 888, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2035⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 888], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2035⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 952], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2035⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 984], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2035⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1000], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2035⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2035]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2035) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 691) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 19) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexLeft modelSplit63_68Length (i := 19) (by decide)]
  unfold modelSplit63_68
  rw [modelIndexLeft modelSplit63_65Length (i := 19) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexLeft modelLeaf63Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2035 := by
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

end Chunk2544

namespace Chunk2545

def targetRow : Rows := [2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1008]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1008], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2036⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 888, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2036⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 2048, 0, 0, 888, 0], ⟨#v[0, 1, 2, 4, 5, 6, 7, 10, 8, 9, 11, 3]⟩, 2036⟩, #v[0, 1, 2, 11, 3, 4, 5, 6, 8, 9, 7, 10]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1008], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2036⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2036]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2036) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 692) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 20) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexLeft modelSplit63_68Length (i := 20) (by decide)]
  unfold modelSplit63_68
  rw [modelIndexLeft modelSplit63_65Length (i := 20) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexLeft modelLeaf63Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2036 := by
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

end Chunk2545

namespace Chunk2546

def targetRow : Rows := [2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1032]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1032], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2037⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2056, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2037⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 2048, 0, 0, 0, 0, 0, 0, 2056, 0], ⟨#v[0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11, 3]⟩, 2037⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 3, 10]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1032], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2037⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2037]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2037) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 693) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 21) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexLeft modelSplit63_68Length (i := 21) (by decide)]
  unfold modelSplit63_68
  rw [modelIndexLeft modelSplit63_65Length (i := 21) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexLeft modelLeaf63Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2037 := by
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

end Chunk2546

namespace Chunk2547

def targetRow : Rows := [2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1048]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1048], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2038⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1064], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2038⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1096], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2038⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1160], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2038⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2072, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2038⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2072, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2038⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 2048, 0, 0, 0, 0, 0, 2072, 0], ⟨#v[0, 1, 2, 4, 10, 5, 6, 7, 8, 9, 11, 3]⟩, 2038⟩, #v[0, 1, 2, 11, 3, 5, 6, 7, 8, 9, 4, 10]), (⟨[3064, 4088, 2296, 2048, 0, 0, 0, 0, 0, 0, 2072, 0], ⟨#v[0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11, 3]⟩, 2038⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 3, 10]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1048], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2038⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1064], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2038⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1096], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2038⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1160], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2038⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2038]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2038) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 694) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 22) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexLeft modelSplit63_68Length (i := 22) (by decide)]
  unfold modelSplit63_68
  rw [modelIndexLeft modelSplit63_65Length (i := 22) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexLeft modelLeaf63Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2038 := by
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

end Chunk2547

namespace Chunk2548

def targetRow : Rows := [2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1080]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1080], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2039⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1112], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2039⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1128], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2039⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1176], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2039⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1192], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 2039⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1224], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 2039⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2104, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2039⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2104, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2039⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2104, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2039⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 2048, 0, 0, 0, 0, 2104, 0], ⟨#v[0, 1, 2, 4, 5, 10, 6, 7, 8, 9, 11, 3]⟩, 2039⟩, #v[0, 1, 2, 11, 3, 4, 6, 7, 8, 9, 5, 10]), (⟨[3064, 4088, 2296, 0, 2048, 0, 0, 0, 0, 0, 2104, 0], ⟨#v[0, 1, 2, 4, 10, 5, 6, 7, 8, 9, 11, 3]⟩, 2039⟩, #v[0, 1, 2, 11, 3, 5, 6, 7, 8, 9, 4, 10]), (⟨[3064, 4088, 2296, 2048, 0, 0, 0, 0, 0, 0, 2104, 0], ⟨#v[0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11, 3]⟩, 2039⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 3, 10]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1080], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2039⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1112], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2039⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1128], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2039⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1176], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2039⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2039]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2039) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 695) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 23) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexLeft modelSplit63_68Length (i := 23) (by decide)]
  unfold modelSplit63_68
  rw [modelIndexLeft modelSplit63_65Length (i := 23) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexLeft modelLeaf63Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2039 := by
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

end Chunk2548

namespace Chunk2549

def targetRow : Rows := [2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1080]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1192], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 2039⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1224], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 2039⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2039]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2039) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 695) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 23) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexLeft modelSplit63_68Length (i := 23) (by decide)]
  unfold modelSplit63_68
  rw [modelIndexLeft modelSplit63_65Length (i := 23) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexLeft modelLeaf63Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2039 := by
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

end Chunk2549

namespace Chunk2550

def targetRow : Rows := [2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1144]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1144], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2040⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1208], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2040⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1240], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2040⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1256], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2040⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2168, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2040⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2168, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2040⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2168, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2040⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2168, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2040⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 2048, 0, 0, 0, 2168, 0], ⟨#v[0, 1, 2, 4, 5, 6, 10, 7, 8, 9, 11, 3]⟩, 2040⟩, #v[0, 1, 2, 11, 3, 4, 5, 7, 8, 9, 6, 10]), (⟨[3064, 4088, 2296, 0, 0, 2048, 0, 0, 0, 0, 2168, 0], ⟨#v[0, 1, 2, 4, 5, 10, 6, 7, 8, 9, 11, 3]⟩, 2040⟩, #v[0, 1, 2, 11, 3, 4, 6, 7, 8, 9, 5, 10]), (⟨[3064, 4088, 2296, 0, 2048, 0, 0, 0, 0, 0, 2168, 0], ⟨#v[0, 1, 2, 4, 10, 5, 6, 7, 8, 9, 11, 3]⟩, 2040⟩, #v[0, 1, 2, 11, 3, 5, 6, 7, 8, 9, 4, 10]), (⟨[3064, 4088, 2296, 2048, 0, 0, 0, 0, 0, 0, 2168, 0], ⟨#v[0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11, 3]⟩, 2040⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 3, 10]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1144], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2040⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1208], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2040⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1240], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2040⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1256], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2040⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2040]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2040) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 696) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 24) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexLeft modelSplit63_68Length (i := 24) (by decide)]
  unfold modelSplit63_68
  rw [modelIndexLeft modelSplit63_65Length (i := 24) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexLeft modelLeaf63Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2040 := by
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

end Chunk2550

namespace Chunk2551

def targetRow : Rows := [2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1272]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1272], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2041⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2296, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2041⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2296, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2041⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2296, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2041⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2296, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2041⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2296, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2041⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 2048, 0, 0, 2296, 0], ⟨#v[0, 1, 2, 4, 5, 6, 7, 10, 8, 9, 11, 3]⟩, 2041⟩, #v[0, 1, 2, 11, 3, 4, 5, 6, 8, 9, 7, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 2048, 0, 0, 0, 2296, 0], ⟨#v[0, 1, 2, 4, 5, 6, 10, 7, 8, 9, 11, 3]⟩, 2041⟩, #v[0, 1, 2, 11, 3, 4, 5, 7, 8, 9, 6, 10]), (⟨[3064, 4088, 2296, 0, 0, 2048, 0, 0, 0, 0, 2296, 0], ⟨#v[0, 1, 2, 4, 5, 10, 6, 7, 8, 9, 11, 3]⟩, 2041⟩, #v[0, 1, 2, 11, 3, 4, 6, 7, 8, 9, 5, 10]), (⟨[3064, 4088, 2296, 0, 2048, 0, 0, 0, 0, 0, 2296, 0], ⟨#v[0, 1, 2, 4, 10, 5, 6, 7, 8, 9, 11, 3]⟩, 2041⟩, #v[0, 1, 2, 11, 3, 5, 6, 7, 8, 9, 4, 10]), (⟨[3064, 4088, 2296, 2048, 0, 0, 0, 0, 0, 0, 2296, 0], ⟨#v[0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11, 3]⟩, 2041⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 3, 10]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1272], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2041⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2041]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2041) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 697) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 25) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexLeft modelSplit63_68Length (i := 25) (by decide)]
  unfold modelSplit63_68
  rw [modelIndexLeft modelSplit63_65Length (i := 25) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexLeft modelLeaf63Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2041 := by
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

end Chunk2551

namespace Chunk2552

def targetRow : Rows := [2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1288]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1288], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2042⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1544], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2042⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2312, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2042⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 2048, 0, 0, 0, 0, 0, 0, 2312, 0], ⟨#v[0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11, 3]⟩, 2042⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 3, 10]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1288], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2042⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1544], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2042⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2042]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2042) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 698) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 26) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexLeft modelSplit63_68Length (i := 26) (by decide)]
  unfold modelSplit63_68
  rw [modelIndexLeft modelSplit63_65Length (i := 26) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexLeft modelLeaf63Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2042 := by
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

end Chunk2552

namespace Chunk2553

def targetRow : Rows := [2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1304]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1304], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2043⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1320], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2043⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1352], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2043⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1416], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2043⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1560], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2043⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1576], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 2043⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1608], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 2043⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1672], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 9, 8, 10, 11]⟩, 2043⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 9, 8, 10, 11]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2328, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2043⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2328, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2043⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 2048, 0, 0, 0, 0, 0, 2328, 0], ⟨#v[0, 1, 2, 4, 10, 5, 6, 7, 8, 9, 11, 3]⟩, 2043⟩, #v[0, 1, 2, 11, 3, 5, 6, 7, 8, 9, 4, 10]), (⟨[3064, 4088, 2296, 2048, 0, 0, 0, 0, 0, 0, 2328, 0], ⟨#v[0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11, 3]⟩, 2043⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 3, 10]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1304], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2043⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1320], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2043⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1352], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2043⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1416], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2043⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2043]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2043) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 699) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 27) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexLeft modelSplit63_68Length (i := 27) (by decide)]
  unfold modelSplit63_68
  rw [modelIndexLeft modelSplit63_65Length (i := 27) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexLeft modelLeaf63Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2043 := by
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

end Chunk2553

namespace Chunk2554

def targetRow : Rows := [2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1304]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1560], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2043⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1576], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 2043⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1608], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 2043⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1672], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 9, 8, 10, 11]⟩, 2043⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2043]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2043) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 699) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 27) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexLeft modelSplit63_68Length (i := 27) (by decide)]
  unfold modelSplit63_68
  rw [modelIndexLeft modelSplit63_65Length (i := 27) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexLeft modelLeaf63Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2043 := by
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

end Chunk2554

namespace Chunk2555

def targetRow : Rows := [2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1336]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1336], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2044⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1368], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2044⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1384], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2044⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1432], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2044⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1448], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 2044⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1480], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 2044⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1592], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2044⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1624], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 2044⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1640], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]⟩, 2044⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1688], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 10, 11]⟩, 2044⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1704], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 9, 8, 10, 11]⟩, 2044⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 9, 8, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1736], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 2044⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2360, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2044⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2360, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2044⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2360, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2044⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 2048, 0, 0, 0, 0, 2360, 0], ⟨#v[0, 1, 2, 4, 5, 10, 6, 7, 8, 9, 11, 3]⟩, 2044⟩, #v[0, 1, 2, 11, 3, 4, 6, 7, 8, 9, 5, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2044]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2044) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 700) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 28) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexLeft modelSplit63_68Length (i := 28) (by decide)]
  unfold modelSplit63_68
  rw [modelIndexLeft modelSplit63_65Length (i := 28) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexLeft modelLeaf63Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2044 := by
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

end Chunk2555

namespace Chunk2556

def targetRow : Rows := [2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1336]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 4088, 2296, 0, 2048, 0, 0, 0, 0, 0, 2360, 0], ⟨#v[0, 1, 2, 4, 10, 5, 6, 7, 8, 9, 11, 3]⟩, 2044⟩, #v[0, 1, 2, 11, 3, 5, 6, 7, 8, 9, 4, 10]), (⟨[3064, 4088, 2296, 2048, 0, 0, 0, 0, 0, 0, 2360, 0], ⟨#v[0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11, 3]⟩, 2044⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 3, 10]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1336], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2044⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1368], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2044⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1384], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2044⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1432], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2044⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1448], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 2044⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1480], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 2044⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1592], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2044⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1624], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 2044⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1640], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]⟩, 2044⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1688], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 9, 8, 10, 11]⟩, 2044⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 9, 8, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1704], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 9, 8, 10, 11]⟩, 2044⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 9, 8, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1736], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 2044⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2044]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2044) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 700) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 28) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexLeft modelSplit63_68Length (i := 28) (by decide)]
  unfold modelSplit63_68
  rw [modelIndexLeft modelSplit63_65Length (i := 28) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexLeft modelLeaf63Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2044 := by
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

end Chunk2556

namespace Chunk2557

def targetRow : Rows := [2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1400]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1400], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2045⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1464], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2045⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1496], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2045⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1512], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2045⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1656], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2045⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1720], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 2045⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1752], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 10, 11]⟩, 2045⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1768], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 9, 8, 10, 11]⟩, 2045⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 9, 8, 10, 11]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2424, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2045⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2424, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2045⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2424, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2045⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2424, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2045⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 2048, 0, 0, 0, 2424, 0], ⟨#v[0, 1, 2, 4, 5, 6, 10, 7, 8, 9, 11, 3]⟩, 2045⟩, #v[0, 1, 2, 11, 3, 4, 5, 7, 8, 9, 6, 10]), (⟨[3064, 4088, 2296, 0, 0, 2048, 0, 0, 0, 0, 2424, 0], ⟨#v[0, 1, 2, 4, 5, 10, 6, 7, 8, 9, 11, 3]⟩, 2045⟩, #v[0, 1, 2, 11, 3, 4, 6, 7, 8, 9, 5, 10]), (⟨[3064, 4088, 2296, 0, 2048, 0, 0, 0, 0, 0, 2424, 0], ⟨#v[0, 1, 2, 4, 10, 5, 6, 7, 8, 9, 11, 3]⟩, 2045⟩, #v[0, 1, 2, 11, 3, 5, 6, 7, 8, 9, 4, 10]), (⟨[3064, 4088, 2296, 2048, 0, 0, 0, 0, 0, 0, 2424, 0], ⟨#v[0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11, 3]⟩, 2045⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 3, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2045]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2045) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 701) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 29) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexLeft modelSplit63_68Length (i := 29) (by decide)]
  unfold modelSplit63_68
  rw [modelIndexLeft modelSplit63_65Length (i := 29) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexLeft modelLeaf63Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2045 := by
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

end Chunk2557

namespace Chunk2558

def targetRow : Rows := [2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1400]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1400], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2045⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1464], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2045⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1496], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2045⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1512], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2045⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1656], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2045⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1720], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 2045⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1752], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 9, 8, 10, 11]⟩, 2045⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 9, 8, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1768], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 9, 8, 10, 11]⟩, 2045⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2045]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2045) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 701) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 29) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexLeft modelSplit63_68Length (i := 29) (by decide)]
  unfold modelSplit63_68
  rw [modelIndexLeft modelSplit63_65Length (i := 29) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexLeft modelLeaf63Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2045 := by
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

end Chunk2558

namespace Chunk2559

def targetRow : Rows := [2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1528]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1528], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2046⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1784], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2046⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2552, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2046⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2552, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2046⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2552, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2046⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2552, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2046⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2552, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2046⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 2048, 0, 0, 2552, 0], ⟨#v[0, 1, 2, 4, 5, 6, 7, 10, 8, 9, 11, 3]⟩, 2046⟩, #v[0, 1, 2, 11, 3, 4, 5, 6, 8, 9, 7, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 2048, 0, 0, 0, 2552, 0], ⟨#v[0, 1, 2, 4, 5, 6, 10, 7, 8, 9, 11, 3]⟩, 2046⟩, #v[0, 1, 2, 11, 3, 4, 5, 7, 8, 9, 6, 10]), (⟨[3064, 4088, 2296, 0, 0, 2048, 0, 0, 0, 0, 2552, 0], ⟨#v[0, 1, 2, 4, 5, 10, 6, 7, 8, 9, 11, 3]⟩, 2046⟩, #v[0, 1, 2, 11, 3, 4, 6, 7, 8, 9, 5, 10]), (⟨[3064, 4088, 2296, 0, 2048, 0, 0, 0, 0, 0, 2552, 0], ⟨#v[0, 1, 2, 4, 10, 5, 6, 7, 8, 9, 11, 3]⟩, 2046⟩, #v[0, 1, 2, 11, 3, 5, 6, 7, 8, 9, 4, 10]), (⟨[3064, 4088, 2296, 2048, 0, 0, 0, 0, 0, 0, 2552, 0], ⟨#v[0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11, 3]⟩, 2046⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 3, 10]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1528], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2046⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1784], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2046⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2046]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2046) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 702) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 30) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexLeft modelSplit63_68Length (i := 30) (by decide)]
  unfold modelSplit63_68
  rw [modelIndexLeft modelSplit63_65Length (i := 30) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexLeft modelLeaf63Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2046 := by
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

end Chunk2559

namespace Chunk2560

def targetRow : Rows := [2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1800]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1800], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2047⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2824, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2047⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 2048, 0, 0, 0, 0, 0, 0, 2824, 0], ⟨#v[0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11, 3]⟩, 2047⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 3, 10]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1800], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2047⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2047]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2047) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 703) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 31) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexLeft modelSplit63_68Length (i := 31) (by decide)]
  unfold modelSplit63_68
  rw [modelIndexLeft modelSplit63_65Length (i := 31) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexLeft modelLeaf63Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2047 := by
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

end Chunk2560

namespace Chunk2561

def targetRow : Rows := [2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1816]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1816], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2048⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1832], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2048⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1864], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2048⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1928], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2048⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2840, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2048⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2840, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2048⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 2048, 0, 0, 0, 0, 0, 2840, 0], ⟨#v[0, 1, 2, 4, 10, 5, 6, 7, 8, 9, 11, 3]⟩, 2048⟩, #v[0, 1, 2, 11, 3, 5, 6, 7, 8, 9, 4, 10]), (⟨[3064, 4088, 2296, 2048, 0, 0, 0, 0, 0, 0, 2840, 0], ⟨#v[0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11, 3]⟩, 2048⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 3, 10]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1816], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2048⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1832], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2048⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1864], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2048⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1928], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2048⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2048]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2048) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 704) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 32) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexLeft modelSplit63_68Length (i := 32) (by decide)]
  unfold modelSplit63_68
  rw [modelIndexLeft modelSplit63_65Length (i := 32) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexRight modelLeaf63Length (i := 32) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2048 := by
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

end Chunk2561

namespace Chunk2562

def targetRow : Rows := [2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1848]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1848], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2049⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1880], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2049⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1896], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2049⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1944], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2049⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1960], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 2049⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1992], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 2049⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2872, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2049⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2872, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2049⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2872, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2049⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 2048, 0, 0, 0, 0, 2872, 0], ⟨#v[0, 1, 2, 4, 5, 10, 6, 7, 8, 9, 11, 3]⟩, 2049⟩, #v[0, 1, 2, 11, 3, 4, 6, 7, 8, 9, 5, 10]), (⟨[3064, 4088, 2296, 0, 2048, 0, 0, 0, 0, 0, 2872, 0], ⟨#v[0, 1, 2, 4, 10, 5, 6, 7, 8, 9, 11, 3]⟩, 2049⟩, #v[0, 1, 2, 11, 3, 5, 6, 7, 8, 9, 4, 10]), (⟨[3064, 4088, 2296, 2048, 0, 0, 0, 0, 0, 0, 2872, 0], ⟨#v[0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11, 3]⟩, 2049⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 3, 10]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1848], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2049⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1880], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2049⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1896], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2049⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1944], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2049⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2049]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2049) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 705) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 33) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexLeft modelSplit63_68Length (i := 33) (by decide)]
  unfold modelSplit63_68
  rw [modelIndexLeft modelSplit63_65Length (i := 33) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexRight modelLeaf63Length (i := 33) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2049 := by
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

end Chunk2562

namespace Chunk2563

def targetRow : Rows := [2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1848]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1960], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 2049⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1992], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 2049⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2049]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2049) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 705) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 33) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexLeft modelSplit63_68Length (i := 33) (by decide)]
  unfold modelSplit63_68
  rw [modelIndexLeft modelSplit63_65Length (i := 33) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexRight modelLeaf63Length (i := 33) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2049 := by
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

end Chunk2563

namespace Chunk2564

def targetRow : Rows := [2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1912]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1912], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2050⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1976], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2050⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 2008], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2050⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 2024], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2050⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2936, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2050⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2936, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2050⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2936, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2050⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 2936, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2050⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2296, 0, 0, 0, 2048, 0, 0, 0, 2936, 0], ⟨#v[0, 1, 2, 4, 5, 6, 10, 7, 8, 9, 11, 3]⟩, 2050⟩, #v[0, 1, 2, 11, 3, 4, 5, 7, 8, 9, 6, 10]), (⟨[3064, 4088, 2296, 0, 0, 2048, 0, 0, 0, 0, 2936, 0], ⟨#v[0, 1, 2, 4, 5, 10, 6, 7, 8, 9, 11, 3]⟩, 2050⟩, #v[0, 1, 2, 11, 3, 4, 6, 7, 8, 9, 5, 10]), (⟨[3064, 4088, 2296, 0, 2048, 0, 0, 0, 0, 0, 2936, 0], ⟨#v[0, 1, 2, 4, 10, 5, 6, 7, 8, 9, 11, 3]⟩, 2050⟩, #v[0, 1, 2, 11, 3, 5, 6, 7, 8, 9, 4, 10]), (⟨[3064, 4088, 2296, 2048, 0, 0, 0, 0, 0, 0, 2936, 0], ⟨#v[0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11, 3]⟩, 2050⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 3, 10]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1912], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2050⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1976], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2050⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 2008], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2050⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 2024], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2050⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2050]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2050) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 706) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 34) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexLeft modelSplit63_68Length (i := 34) (by decide)]
  unfold modelSplit63_68
  rw [modelIndexLeft modelSplit63_65Length (i := 34) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexRight modelLeaf63Length (i := 34) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2050 := by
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

end Chunk2564

namespace Chunk2565

def targetRow : Rows := [2040, 4088, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2051⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 4088, 2552, 0, 0, 0, 0, 0, 0, 0, 0, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2051⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2552, 0, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2051⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2552, 0, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2051⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2552, 0, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2051⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2552, 0, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2051⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 4088, 2552, 0, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2051⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 4088, 2552, 0, 0, 0, 0, 0, 2048, 0, 0, 0], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 10, 9, 11, 3]⟩, 2051⟩, #v[0, 1, 2, 11, 3, 4, 5, 6, 7, 9, 8, 10]), (⟨[3064, 4088, 2552, 0, 0, 0, 0, 2048, 0, 0, 0, 0], ⟨#v[0, 1, 2, 4, 5, 6, 7, 10, 8, 9, 11, 3]⟩, 2051⟩, #v[0, 1, 2, 11, 3, 4, 5, 6, 8, 9, 7, 10]), (⟨[3064, 4088, 2552, 0, 0, 0, 2048, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 4, 5, 6, 10, 7, 8, 9, 11, 3]⟩, 2051⟩, #v[0, 1, 2, 11, 3, 4, 5, 7, 8, 9, 6, 10]), (⟨[3064, 4088, 2552, 0, 0, 2048, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 4, 5, 10, 6, 7, 8, 9, 11, 3]⟩, 2051⟩, #v[0, 1, 2, 11, 3, 4, 6, 7, 8, 9, 5, 10]), (⟨[3064, 4088, 2552, 0, 2048, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 4, 10, 5, 6, 7, 8, 9, 11, 3]⟩, 2051⟩, #v[0, 1, 2, 11, 3, 5, 6, 7, 8, 9, 4, 10]), (⟨[3064, 4088, 2552, 2048, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11, 3]⟩, 2051⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 3, 10]), (⟨[4088, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 0], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2051⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2051]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2051) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 707) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 35) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexLeft modelSplit63_68Length (i := 35) (by decide)]
  unfold modelSplit63_68
  rw [modelIndexLeft modelSplit63_65Length (i := 35) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexRight modelLeaf63Length (i := 35) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2051 := by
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

end Chunk2565

namespace Chunk2566

def targetRow : Rows := [2040, 4088, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2052⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 4088, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2052⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[4088, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2052⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2052]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2052) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 708) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 36) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexLeft modelSplit63_68Length (i := 36) (by decide)]
  unfold modelSplit63_68
  rw [modelIndexLeft modelSplit63_65Length (i := 36) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexRight modelLeaf63Length (i := 36) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2052 := by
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

end Chunk2566

namespace Chunk2567

def targetRow : Rows := [2040, 4088, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2053⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2053⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2053⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2053⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 2053⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[3064, 4088, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2053⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2053⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2053⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2053⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 4088, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2053⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 4088, 2552, 0, 0, 0, 0, 0, 2048, 0, 8, 0], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 10, 9, 11, 3]⟩, 2053⟩, #v[0, 1, 2, 11, 3, 4, 5, 6, 7, 9, 8, 10]), (⟨[3064, 4088, 2552, 0, 0, 0, 0, 2048, 0, 0, 8, 0], ⟨#v[0, 1, 2, 4, 5, 6, 7, 10, 8, 9, 11, 3]⟩, 2053⟩, #v[0, 1, 2, 11, 3, 4, 5, 6, 8, 9, 7, 10]), (⟨[3064, 4088, 2552, 0, 0, 0, 2048, 0, 0, 0, 8, 0], ⟨#v[0, 1, 2, 4, 5, 6, 10, 7, 8, 9, 11, 3]⟩, 2053⟩, #v[0, 1, 2, 11, 3, 4, 5, 7, 8, 9, 6, 10]), (⟨[3064, 4088, 2552, 0, 0, 2048, 0, 0, 0, 0, 8, 0], ⟨#v[0, 1, 2, 4, 5, 10, 6, 7, 8, 9, 11, 3]⟩, 2053⟩, #v[0, 1, 2, 11, 3, 4, 6, 7, 8, 9, 5, 10]), (⟨[3064, 4088, 2552, 0, 2048, 0, 0, 0, 0, 0, 8, 0], ⟨#v[0, 1, 2, 4, 10, 5, 6, 7, 8, 9, 11, 3]⟩, 2053⟩, #v[0, 1, 2, 11, 3, 5, 6, 7, 8, 9, 4, 10]), (⟨[4088, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2053⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2053]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2053) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 709) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 37) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexLeft modelSplit63_68Length (i := 37) (by decide)]
  unfold modelSplit63_68
  rw [modelIndexLeft modelSplit63_65Length (i := 37) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexRight modelLeaf63Length (i := 37) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2053 := by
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

end Chunk2567

#print axioms Chunk2544.target_located
#print axioms Chunk2544.route_verified
#print axioms Chunk2545.target_located
#print axioms Chunk2545.route_verified
#print axioms Chunk2546.target_located
#print axioms Chunk2546.route_verified
#print axioms Chunk2547.target_located
#print axioms Chunk2547.route_verified
#print axioms Chunk2548.target_located
#print axioms Chunk2548.route_verified
#print axioms Chunk2549.target_located
#print axioms Chunk2549.route_verified
#print axioms Chunk2550.target_located
#print axioms Chunk2550.route_verified
#print axioms Chunk2551.target_located
#print axioms Chunk2551.route_verified
#print axioms Chunk2552.target_located
#print axioms Chunk2552.route_verified
#print axioms Chunk2553.target_located
#print axioms Chunk2553.route_verified
#print axioms Chunk2554.target_located
#print axioms Chunk2554.route_verified
#print axioms Chunk2555.target_located
#print axioms Chunk2555.route_verified
#print axioms Chunk2556.target_located
#print axioms Chunk2556.route_verified
#print axioms Chunk2557.target_located
#print axioms Chunk2557.route_verified
#print axioms Chunk2558.target_located
#print axioms Chunk2558.route_verified
#print axioms Chunk2559.target_located
#print axioms Chunk2559.route_verified
#print axioms Chunk2560.target_located
#print axioms Chunk2560.route_verified
#print axioms Chunk2561.target_located
#print axioms Chunk2561.route_verified
#print axioms Chunk2562.target_located
#print axioms Chunk2562.route_verified
#print axioms Chunk2563.target_located
#print axioms Chunk2563.route_verified
#print axioms Chunk2564.target_located
#print axioms Chunk2564.route_verified
#print axioms Chunk2565.target_located
#print axioms Chunk2565.route_verified
#print axioms Chunk2566.target_located
#print axioms Chunk2566.route_verified
#print axioms Chunk2567.target_located
#print axioms Chunk2567.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
