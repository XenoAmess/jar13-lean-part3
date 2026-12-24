module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk2088

def targetRow : Rows := [1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1674⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1674⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1674⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1674⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1674⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1674⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 56, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1674⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 56, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1674⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 56, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1674⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1674]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1674) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 330) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 330) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexLeft modelSplit52_57Length (i := 10) (by decide)]
  unfold modelSplit52_57
  rw [modelIndexLeft modelSplit52_54Length (i := 10) (by decide)]
  unfold modelSplit52_54
  rw [modelIndexLeft modelLeaf52Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1674 := by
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

end Chunk2088

namespace Chunk2089

def targetRow : Rows := [1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 112], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1675⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 176], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1675⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 208], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1675⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 224], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1675⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 56, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1675⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 56, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1675⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1675]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1675) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 331) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 331) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexLeft modelSplit52_57Length (i := 11) (by decide)]
  unfold modelSplit52_57
  rw [modelIndexLeft modelSplit52_54Length (i := 11) (by decide)]
  unfold modelSplit52_54
  rw [modelIndexLeft modelLeaf52Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1675 := by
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

end Chunk2089

namespace Chunk2090

def targetRow : Rows := [1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1676⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1676⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1676⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1676⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 120, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1676⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 120, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1676⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 120, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1676⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 120, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1676⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1676]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1676) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 332) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 332) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexLeft modelSplit52_57Length (i := 12) (by decide)]
  unfold modelSplit52_57
  rw [modelIndexLeft modelSplit52_54Length (i := 12) (by decide)]
  unfold modelSplit52_54
  rw [modelIndexLeft modelLeaf52Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1676 := by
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

end Chunk2090

namespace Chunk2091

def targetRow : Rows := [1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 240], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1677⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 120, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1677⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1677]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1677) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 333) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 333) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexLeft modelSplit52_57Length (i := 13) (by decide)]
  unfold modelSplit52_57
  rw [modelIndexLeft modelSplit52_54Length (i := 13) (by decide)]
  unfold modelSplit52_54
  rw [modelIndexLeft modelLeaf52Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1677 := by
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

end Chunk2091

namespace Chunk2092

def targetRow : Rows := [1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1678⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1678⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1678⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1678⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1678⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1678⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1678]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1678) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 334) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 334) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexLeft modelSplit52_57Length (i := 14) (by decide)]
  unfold modelSplit52_57
  rw [modelIndexLeft modelSplit52_54Length (i := 14) (by decide)]
  unfold modelSplit52_54
  rw [modelIndexLeft modelLeaf52Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1678 := by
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

end Chunk2092

namespace Chunk2093

def targetRow : Rows := [1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1679⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1679⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1679⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1679⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1679⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1679⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1679⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1679]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1679) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 335) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 335) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexLeft modelSplit52_57Length (i := 15) (by decide)]
  unfold modelSplit52_57
  rw [modelIndexLeft modelSplit52_54Length (i := 15) (by decide)]
  unfold modelSplit52_54
  rw [modelIndexLeft modelLeaf52Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1679 := by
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

end Chunk2093

namespace Chunk2094

def targetRow : Rows := [1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 264]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1680⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1680⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1680⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1680]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1680) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 336) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 336) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexLeft modelSplit52_57Length (i := 16) (by decide)]
  unfold modelSplit52_57
  rw [modelIndexLeft modelSplit52_54Length (i := 16) (by decide)]
  unfold modelSplit52_54
  rw [modelIndexLeft modelLeaf52Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1680 := by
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

end Chunk2094

namespace Chunk2095

def targetRow : Rows := [1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 272]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 272], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1681⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 288], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1681⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 320], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1681⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 384], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1681⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 528], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1681⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 544], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 1681⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 576], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 1681⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 640], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 9, 8, 10, 11]⟩, 1681⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 9, 8, 10, 11]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1681⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1681⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1681⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1681⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1681]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1681) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 337) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 337) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexLeft modelSplit52_57Length (i := 17) (by decide)]
  unfold modelSplit52_57
  rw [modelIndexLeft modelSplit52_54Length (i := 17) (by decide)]
  unfold modelSplit52_54
  rw [modelIndexLeft modelLeaf52Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1681 := by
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

end Chunk2095

namespace Chunk2096

def targetRow : Rows := [1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 280]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1682⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 296], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1682⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 328], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1682⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 392], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1682⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1682⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 1682⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 1682⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 9, 8, 10, 11]⟩, 1682⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 9, 8, 10, 11]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1682⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1682⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1682]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1682) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 338) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 338) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexLeft modelSplit52_57Length (i := 18) (by decide)]
  unfold modelSplit52_57
  rw [modelIndexLeft modelSplit52_54Length (i := 18) (by decide)]
  unfold modelSplit52_54
  rw [modelIndexLeft modelLeaf52Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1682 := by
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

end Chunk2096

namespace Chunk2097

def targetRow : Rows := [1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 304]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 304], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1683⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 336], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1683⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 352], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1683⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 400], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1683⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 416], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1683⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 448], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1683⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 560], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1683⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 592], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 1683⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 608], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]⟩, 1683⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 656], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 10, 11]⟩, 1683⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 672], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 9, 8, 10, 11]⟩, 1683⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 9, 8, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 704], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 1683⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1683⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1683⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 280, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1683⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1683]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1683) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 339) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 339) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexLeft modelSplit52_57Length (i := 19) (by decide)]
  unfold modelSplit52_57
  rw [modelIndexLeft modelSplit52_54Length (i := 19) (by decide)]
  unfold modelSplit52_54
  rw [modelIndexLeft modelLeaf52Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1683 := by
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

end Chunk2097

namespace Chunk2098

def targetRow : Rows := [1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 312]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 312], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1684⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 344], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1684⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 360], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1684⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 408], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1684⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 424], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1684⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 456], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1684⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1684⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 1684⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]⟩, 1684⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 10, 11]⟩, 1684⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 680], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 9, 8, 10, 11]⟩, 1684⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 9, 8, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 712], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 1684⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 312, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1684⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 312, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1684⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 312, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1684⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1684]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1684) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 340) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 340) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexLeft modelSplit52_57Length (i := 20) (by decide)]
  unfold modelSplit52_57
  rw [modelIndexLeft modelSplit52_54Length (i := 20) (by decide)]
  unfold modelSplit52_54
  rw [modelIndexLeft modelLeaf52Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1684 := by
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

end Chunk2098

namespace Chunk2099

def targetRow : Rows := [1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 368]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 368], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1685⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 432], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1685⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 464], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1685⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 480], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1685⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 624], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1685⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 688], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 1685⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 720], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 10, 11]⟩, 1685⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 736], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 9, 8, 10, 11]⟩, 1685⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 9, 8, 10, 11]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 312, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1685⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 312, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1685⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1685]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1685) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 341) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 341) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexLeft modelSplit52_57Length (i := 21) (by decide)]
  unfold modelSplit52_57
  rw [modelIndexLeft modelSplit52_54Length (i := 21) (by decide)]
  unfold modelSplit52_54
  rw [modelIndexLeft modelLeaf52Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1685 := by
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

end Chunk2099

namespace Chunk2100

def targetRow : Rows := [1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 376]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1686⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 440], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1686⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 472], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1686⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 488], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1686⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1686⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 1686⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 728], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 10, 11]⟩, 1686⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 744], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 9, 8, 10, 11]⟩, 1686⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 9, 8, 10, 11]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1686⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1686⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1686⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1686⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1686]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1686) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 342) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 342) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexLeft modelSplit52_57Length (i := 22) (by decide)]
  unfold modelSplit52_57
  rw [modelIndexLeft modelSplit52_54Length (i := 22) (by decide)]
  unfold modelSplit52_54
  rw [modelIndexLeft modelLeaf52Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1686 := by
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

end Chunk2100

namespace Chunk2101

def targetRow : Rows := [1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 496]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 496], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1687⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 752], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1687⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 376, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1687⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1687]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1687) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 343) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 343) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexLeft modelSplit52_57Length (i := 23) (by decide)]
  unfold modelSplit52_57
  rw [modelIndexLeft modelSplit52_54Length (i := 23) (by decide)]
  unfold modelSplit52_54
  rw [modelIndexLeft modelLeaf52Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1687 := by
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

end Chunk2101

namespace Chunk2102

def targetRow : Rows := [1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 504]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1688⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1688⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1688⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1688⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1688⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1688⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 504, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1688⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1688]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1688) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 344) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 344) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexLeft modelSplit52_57Length (i := 24) (by decide)]
  unfold modelSplit52_57
  rw [modelIndexLeft modelSplit52_54Length (i := 24) (by decide)]
  unfold modelSplit52_54
  rw [modelIndexLeft modelLeaf52Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1688 := by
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

end Chunk2102

namespace Chunk2103

def targetRow : Rows := [1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 768]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1689⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1689⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1689⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1689⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1689⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 768, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1689⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1689]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1689) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 345) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 345) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexLeft modelSplit52_57Length (i := 25) (by decide)]
  unfold modelSplit52_57
  rw [modelIndexLeft modelSplit52_54Length (i := 25) (by decide)]
  unfold modelSplit52_54
  rw [modelIndexLeft modelLeaf52Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1689 := by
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

end Chunk2103

namespace Chunk2104

def targetRow : Rows := [1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 776]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 776], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1690⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1690⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1690]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1690) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 346) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 346) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexLeft modelSplit52_57Length (i := 26) (by decide)]
  unfold modelSplit52_57
  rw [modelIndexLeft modelSplit52_54Length (i := 26) (by decide)]
  unfold modelSplit52_54
  rw [modelIndexLeft modelLeaf52Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1690 := by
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

end Chunk2104

namespace Chunk2105

def targetRow : Rows := [1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 784]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 784], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1691⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 800], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1691⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 832], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1691⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 896], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1691⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1691⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1691⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1691⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1691⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1691]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1691) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 347) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 347) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexLeft modelSplit52_57Length (i := 27) (by decide)]
  unfold modelSplit52_57
  rw [modelIndexLeft modelSplit52_54Length (i := 27) (by decide)]
  unfold modelSplit52_54
  rw [modelIndexLeft modelLeaf52Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1691 := by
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

end Chunk2105

namespace Chunk2106

def targetRow : Rows := [1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 792]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1692⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 808], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1692⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 840], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1692⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 904], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1692⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1692⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1692⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1692]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1692) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 348) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 348) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexLeft modelSplit52_57Length (i := 28) (by decide)]
  unfold modelSplit52_57
  rw [modelIndexLeft modelSplit52_54Length (i := 28) (by decide)]
  unfold modelSplit52_54
  rw [modelIndexLeft modelLeaf52Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1692 := by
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

end Chunk2106

namespace Chunk2107

def targetRow : Rows := [1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 816]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 816], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1693⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 848], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1693⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 864], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1693⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 912], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1693⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 928], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1693⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 960], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1693⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1693⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1693⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1693⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1693]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1693) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 349) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 349) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexLeft modelSplit52_57Length (i := 29) (by decide)]
  unfold modelSplit52_57
  rw [modelIndexLeft modelSplit52_54Length (i := 29) (by decide)]
  unfold modelSplit52_54
  rw [modelIndexLeft modelLeaf52Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1693 := by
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

end Chunk2107

namespace Chunk2108

def targetRow : Rows := [1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 824]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1694⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 856], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1694⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 872], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1694⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 920], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1694⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 936], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1694⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 968], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1694⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1694⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1694⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1694⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1694]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1694) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 350) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 350) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexLeft modelSplit52_57Length (i := 30) (by decide)]
  unfold modelSplit52_57
  rw [modelIndexLeft modelSplit52_54Length (i := 30) (by decide)]
  unfold modelSplit52_54
  rw [modelIndexLeft modelLeaf52Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1694 := by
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

end Chunk2108

namespace Chunk2109

def targetRow : Rows := [1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 880]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 880], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1695⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 944], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1695⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 976], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1695⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 992], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1695⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1695⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1695⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1695]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1695) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 351) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 351) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexLeft modelSplit52_57Length (i := 31) (by decide)]
  unfold modelSplit52_57
  rw [modelIndexLeft modelSplit52_54Length (i := 31) (by decide)]
  unfold modelSplit52_54
  rw [modelIndexLeft modelLeaf52Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1695 := by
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

end Chunk2109

namespace Chunk2110

def targetRow : Rows := [1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 888]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1696⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 952], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1696⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 984], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1696⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1000], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1696⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 888, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1696⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 888, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1696⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 888, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1696⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 888, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1696⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1696]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1696) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 352) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 352) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexLeft modelSplit52_57Length (i := 32) (by decide)]
  unfold modelSplit52_57
  rw [modelIndexLeft modelSplit52_54Length (i := 32) (by decide)]
  unfold modelSplit52_54
  rw [modelIndexRight modelLeaf52Length (i := 32) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1696 := by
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

end Chunk2110

namespace Chunk2111

def targetRow : Rows := [1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1008]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1008], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1697⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 2296, 0, 0, 0, 0, 0, 0, 0, 888, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1697⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1697]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1697) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 353) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 353) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexLeft modelSplit52_57Length (i := 33) (by decide)]
  unfold modelSplit52_57
  rw [modelIndexLeft modelSplit52_54Length (i := 33) (by decide)]
  unfold modelSplit52_54
  rw [modelIndexRight modelLeaf52Length (i := 33) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1697 := by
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

end Chunk2111

#print axioms Chunk2088.target_located
#print axioms Chunk2088.route_verified
#print axioms Chunk2089.target_located
#print axioms Chunk2089.route_verified
#print axioms Chunk2090.target_located
#print axioms Chunk2090.route_verified
#print axioms Chunk2091.target_located
#print axioms Chunk2091.route_verified
#print axioms Chunk2092.target_located
#print axioms Chunk2092.route_verified
#print axioms Chunk2093.target_located
#print axioms Chunk2093.route_verified
#print axioms Chunk2094.target_located
#print axioms Chunk2094.route_verified
#print axioms Chunk2095.target_located
#print axioms Chunk2095.route_verified
#print axioms Chunk2096.target_located
#print axioms Chunk2096.route_verified
#print axioms Chunk2097.target_located
#print axioms Chunk2097.route_verified
#print axioms Chunk2098.target_located
#print axioms Chunk2098.route_verified
#print axioms Chunk2099.target_located
#print axioms Chunk2099.route_verified
#print axioms Chunk2100.target_located
#print axioms Chunk2100.route_verified
#print axioms Chunk2101.target_located
#print axioms Chunk2101.route_verified
#print axioms Chunk2102.target_located
#print axioms Chunk2102.route_verified
#print axioms Chunk2103.target_located
#print axioms Chunk2103.route_verified
#print axioms Chunk2104.target_located
#print axioms Chunk2104.route_verified
#print axioms Chunk2105.target_located
#print axioms Chunk2105.route_verified
#print axioms Chunk2106.target_located
#print axioms Chunk2106.route_verified
#print axioms Chunk2107.target_located
#print axioms Chunk2107.route_verified
#print axioms Chunk2108.target_located
#print axioms Chunk2108.route_verified
#print axioms Chunk2109.target_located
#print axioms Chunk2109.route_verified
#print axioms Chunk2110.target_located
#print axioms Chunk2110.route_verified
#print axioms Chunk2111.target_located
#print axioms Chunk2111.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
