module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk1800

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 1848]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 1848], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1406⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 1880], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1406⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 1896], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1406⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 1944], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1406⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 1960], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1406⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 1992], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1406⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2872, 776], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1406⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2872, 784], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1406⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2872, 800], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1406⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1406]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1406) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 62) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 62) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexLeft modelSplit42_47Length (i := 62) (by decide)]
  unfold modelSplit42_47
  rw [modelIndexLeft modelSplit42_44Length (i := 62) (by decide)]
  unfold modelSplit42_44
  rw [modelIndexRight modelLeaf42Length (i := 62) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1406 := by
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

end Chunk1800

namespace Chunk1801

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 1912]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 1912], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1407⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 1976], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1407⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 2008], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1407⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 776, 2024], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1407⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 776], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1407⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 784], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1407⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 800], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1407⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 832], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1407⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1407]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1407) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 63) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 63) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexLeft modelSplit42_47Length (i := 63) (by decide)]
  unfold modelSplit42_47
  rw [modelIndexLeft modelSplit42_44Length (i := 63) (by decide)]
  unfold modelSplit42_44
  rw [modelIndexRight modelLeaf42Length (i := 63) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1407 := by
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

end Chunk1801

namespace Chunk1802

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 792]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1408⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1408]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1408) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 64) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 64) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexLeft modelSplit42_47Length (i := 64) (by decide)]
  unfold modelSplit42_47
  rw [modelIndexRight modelSplit42_44Length (i := 64) (by decide)]
  unfold modelSplit44_47
  rw [modelIndexLeft modelLeaf44Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1408 := by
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

end Chunk1802

namespace Chunk1803

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 808]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 808], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1409⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 816], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1409⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 840], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1409⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 848], ⟨#v[0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11]⟩, 1409⟩, #v[0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 904], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1409⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 912], ⟨#v[0, 1, 2, 4, 3, 6, 7, 5, 8, 9, 10, 11]⟩, 1409⟩, #v[0, 1, 2, 4, 3, 7, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1409]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1409) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 65) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 65) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexLeft modelSplit42_47Length (i := 65) (by decide)]
  unfold modelSplit42_47
  rw [modelIndexRight modelSplit42_44Length (i := 65) (by decide)]
  unfold modelSplit44_47
  rw [modelIndexLeft modelLeaf44Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1409 := by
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

end Chunk1803

namespace Chunk1804

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 824]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1410⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 856], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1410⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 920], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1410⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1410⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 808], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 1410⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 816], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 1410⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1410]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1410) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 66) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 66) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexLeft modelSplit42_47Length (i := 66) (by decide)]
  unfold modelSplit42_47
  rw [modelIndexRight modelSplit42_44Length (i := 66) (by decide)]
  unfold modelSplit44_47
  rw [modelIndexLeft modelLeaf44Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1410 := by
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

end Chunk1804

namespace Chunk1805

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 864]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 864], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1411⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 928], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1411⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 960], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1411⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1411]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1411) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 67) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 67) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexLeft modelSplit42_47Length (i := 67) (by decide)]
  unfold modelSplit42_47
  rw [modelIndexRight modelSplit42_44Length (i := 67) (by decide)]
  unfold modelSplit44_47
  rw [modelIndexLeft modelLeaf44Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1411 := by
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

end Chunk1805

namespace Chunk1806

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 872]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 872], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1412⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 880], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1412⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 936], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1412⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 944], ⟨#v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]⟩, 1412⟩, #v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 968], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1412⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 976], ⟨#v[0, 1, 2, 4, 3, 7, 5, 6, 8, 9, 10, 11]⟩, 1412⟩, #v[0, 1, 2, 4, 3, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 840], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 1412⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 848], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 1412⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 864], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 1412⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 904], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 1412⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 912], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 1412⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 928], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 1412⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1412]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1412) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 68) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 68) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexLeft modelSplit42_47Length (i := 68) (by decide)]
  unfold modelSplit42_47
  rw [modelIndexRight modelSplit42_44Length (i := 68) (by decide)]
  unfold modelSplit44_47
  rw [modelIndexLeft modelLeaf44Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1412 := by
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

end Chunk1806

namespace Chunk1807

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 888]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1413⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 952], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1413⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 984], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1413⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1413⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 808], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 1413⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 816], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 1413⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 840], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 1413⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 848], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 1413⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 864], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 1413⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1413]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1413) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 69) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 69) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexLeft modelSplit42_47Length (i := 69) (by decide)]
  unfold modelSplit42_47
  rw [modelIndexRight modelSplit42_44Length (i := 69) (by decide)]
  unfold modelSplit44_47
  rw [modelIndexLeft modelLeaf44Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1413 := by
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

end Chunk1807

namespace Chunk1808

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 992]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 992], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1414⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 960], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 1414⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1414]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1414) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 70) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 70) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexLeft modelSplit42_47Length (i := 70) (by decide)]
  unfold modelSplit42_47
  rw [modelIndexRight modelSplit42_44Length (i := 70) (by decide)]
  unfold modelSplit44_47
  rw [modelIndexLeft modelLeaf44Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1414 := by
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

end Chunk1808

namespace Chunk1809

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 1000]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 1000], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1415⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 1008], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1415⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 904], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 1415⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 912], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 1415⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 928], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 1415⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 960], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 1415⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1415]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1415) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 71) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 71) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexLeft modelSplit42_47Length (i := 71) (by decide)]
  unfold modelSplit42_47
  rw [modelIndexRight modelSplit42_44Length (i := 71) (by decide)]
  unfold modelSplit44_47
  rw [modelIndexLeft modelLeaf44Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1415 := by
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

end Chunk1809

namespace Chunk1810

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 1816]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 1816], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1416⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2840, 792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1416⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1416]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1416) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 72) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 72) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexLeft modelSplit42_47Length (i := 72) (by decide)]
  unfold modelSplit42_47
  rw [modelIndexRight modelSplit42_44Length (i := 72) (by decide)]
  unfold modelSplit44_47
  rw [modelIndexLeft modelLeaf44Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1416 := by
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

end Chunk1810

namespace Chunk1811

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 1848]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 1848], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1417⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 1880], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1417⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 1944], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1417⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2872, 792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1417⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2872, 808], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 1417⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2872, 816], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 1417⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1417]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1417) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 73) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 73) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexLeft modelSplit42_47Length (i := 73) (by decide)]
  unfold modelSplit42_47
  rw [modelIndexRight modelSplit42_44Length (i := 73) (by decide)]
  unfold modelSplit44_47
  rw [modelIndexLeft modelLeaf44Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1417 := by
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

end Chunk1811

namespace Chunk1812

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 1912]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 1912], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1418⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 1976], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1418⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 792, 2008], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1418⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1418⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 808], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 1418⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 816], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 1418⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 840], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 1418⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 848], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 1418⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 864], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 1418⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1418]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1418) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 74) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 74) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexLeft modelSplit42_47Length (i := 74) (by decide)]
  unfold modelSplit42_47
  rw [modelIndexRight modelSplit42_44Length (i := 74) (by decide)]
  unfold modelSplit44_47
  rw [modelIndexLeft modelLeaf44Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1418 := by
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

end Chunk1812

namespace Chunk1813

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 824]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1419⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1419]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1419) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 75) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 75) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexLeft modelSplit42_47Length (i := 75) (by decide)]
  unfold modelSplit42_47
  rw [modelIndexRight modelSplit42_44Length (i := 75) (by decide)]
  unfold modelSplit44_47
  rw [modelIndexLeft modelLeaf44Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1419 := by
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

end Chunk1813

namespace Chunk1814

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 856]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 856], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1420⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 872], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1420⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 880], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1420⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 920], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1420⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 936], ⟨#v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 1420⟩, #v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 944], ⟨#v[0, 1, 2, 5, 3, 4, 7, 6, 8, 9, 10, 11]⟩, 1420⟩, #v[0, 1, 2, 4, 5, 3, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1420]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1420) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 76) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 76) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexLeft modelSplit42_47Length (i := 76) (by decide)]
  unfold modelSplit42_47
  rw [modelIndexRight modelSplit42_44Length (i := 76) (by decide)]
  unfold modelSplit44_47
  rw [modelIndexLeft modelLeaf44Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1420 := by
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

end Chunk1814

namespace Chunk1815

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 888]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1421⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 952], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1421⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1421⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 856], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 1421⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 872], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 1421⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 880], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 1421⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1421]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1421) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 77) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 77) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexLeft modelSplit42_47Length (i := 77) (by decide)]
  unfold modelSplit42_47
  rw [modelIndexRight modelSplit42_44Length (i := 77) (by decide)]
  unfold modelSplit44_47
  rw [modelIndexLeft modelLeaf44Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1421 := by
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

end Chunk1815

namespace Chunk1816

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 968]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 968], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1422⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 976], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1422⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 992], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1422⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1422]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1422) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 78) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 78) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexLeft modelSplit42_47Length (i := 78) (by decide)]
  unfold modelSplit42_47
  rw [modelIndexRight modelSplit42_44Length (i := 78) (by decide)]
  unfold modelSplit44_47
  rw [modelIndexLeft modelLeaf44Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1422 := by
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

end Chunk1816

namespace Chunk1817

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 984]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 984], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1423⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 1000], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1423⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 1008], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1423⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 920], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 1423⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 936], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 1423⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 944], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 1423⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 968], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 1423⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 976], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 1423⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 992], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 1423⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1423]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1423) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 79) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 79) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexLeft modelSplit42_47Length (i := 79) (by decide)]
  unfold modelSplit42_47
  rw [modelIndexRight modelSplit42_44Length (i := 79) (by decide)]
  unfold modelSplit44_47
  rw [modelIndexLeft modelLeaf44Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1423 := by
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

end Chunk1817

namespace Chunk1818

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 1848]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 1848], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1424⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2872, 824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1424⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1424]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1424) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 80) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 80) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexLeft modelSplit42_47Length (i := 80) (by decide)]
  unfold modelSplit42_47
  rw [modelIndexRight modelSplit42_44Length (i := 80) (by decide)]
  unfold modelSplit44_47
  rw [modelIndexLeft modelLeaf44Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1424 := by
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

end Chunk1818

namespace Chunk1819

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 1912]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 1912], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1425⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 824, 1976], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1425⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1425⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 856], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 1425⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 872], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 1425⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 880], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 1425⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1425]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1425) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 81) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 81) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexLeft modelSplit42_47Length (i := 81) (by decide)]
  unfold modelSplit42_47
  rw [modelIndexRight modelSplit42_44Length (i := 81) (by decide)]
  unfold modelSplit44_47
  rw [modelIndexLeft modelLeaf44Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1425 := by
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

end Chunk1819

namespace Chunk1820

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 888]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1426⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1426]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1426) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 82) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 82) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexLeft modelSplit42_47Length (i := 82) (by decide)]
  unfold modelSplit42_47
  rw [modelIndexRight modelSplit42_44Length (i := 82) (by decide)]
  unfold modelSplit44_47
  rw [modelIndexLeft modelLeaf44Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1426 := by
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

end Chunk1820

namespace Chunk1821

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 952]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 952], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1427⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 984], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1427⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 1000], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1427⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 1008], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 1427⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1427]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1427) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 83) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 83) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexLeft modelSplit42_47Length (i := 83) (by decide)]
  unfold modelSplit42_47
  rw [modelIndexRight modelSplit42_44Length (i := 83) (by decide)]
  unfold modelSplit44_47
  rw [modelIndexLeft modelLeaf44Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1427 := by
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

end Chunk1821

namespace Chunk1822

def targetRow : Rows := [1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 1912]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 888, 1912], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1428⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 248, 0, 0, 0, 0, 0, 0, 0, 2936, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1428⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1428]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1428) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 84) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 84) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexLeft modelSplit42_47Length (i := 84) (by decide)]
  unfold modelSplit42_47
  rw [modelIndexRight modelSplit42_44Length (i := 84) (by decide)]
  unfold modelSplit44_47
  rw [modelIndexLeft modelLeaf44Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1428 := by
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

end Chunk1822

namespace Chunk1823

def targetRow : Rows := [1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1429⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1429]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1429) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 85) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 85) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexLeft modelSplit42_47Length (i := 85) (by decide)]
  unfold modelSplit42_47
  rw [modelIndexRight modelSplit42_44Length (i := 85) (by decide)]
  unfold modelSplit44_47
  rw [modelIndexLeft modelLeaf44Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1429 := by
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

end Chunk1823

#print axioms Chunk1800.target_located
#print axioms Chunk1800.route_verified
#print axioms Chunk1801.target_located
#print axioms Chunk1801.route_verified
#print axioms Chunk1802.target_located
#print axioms Chunk1802.route_verified
#print axioms Chunk1803.target_located
#print axioms Chunk1803.route_verified
#print axioms Chunk1804.target_located
#print axioms Chunk1804.route_verified
#print axioms Chunk1805.target_located
#print axioms Chunk1805.route_verified
#print axioms Chunk1806.target_located
#print axioms Chunk1806.route_verified
#print axioms Chunk1807.target_located
#print axioms Chunk1807.route_verified
#print axioms Chunk1808.target_located
#print axioms Chunk1808.route_verified
#print axioms Chunk1809.target_located
#print axioms Chunk1809.route_verified
#print axioms Chunk1810.target_located
#print axioms Chunk1810.route_verified
#print axioms Chunk1811.target_located
#print axioms Chunk1811.route_verified
#print axioms Chunk1812.target_located
#print axioms Chunk1812.route_verified
#print axioms Chunk1813.target_located
#print axioms Chunk1813.route_verified
#print axioms Chunk1814.target_located
#print axioms Chunk1814.route_verified
#print axioms Chunk1815.target_located
#print axioms Chunk1815.route_verified
#print axioms Chunk1816.target_located
#print axioms Chunk1816.route_verified
#print axioms Chunk1817.target_located
#print axioms Chunk1817.route_verified
#print axioms Chunk1818.target_located
#print axioms Chunk1818.route_verified
#print axioms Chunk1819.target_located
#print axioms Chunk1819.route_verified
#print axioms Chunk1820.target_located
#print axioms Chunk1820.route_verified
#print axioms Chunk1821.target_located
#print axioms Chunk1821.route_verified
#print axioms Chunk1822.target_located
#print axioms Chunk1822.route_verified
#print axioms Chunk1823.target_located
#print axioms Chunk1823.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
