module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0936

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 112], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 734⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 176], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 734⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 208], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 734⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 224], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 734⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 832], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 734⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 896], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 734⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 832], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 734⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 896], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 734⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[734]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 734) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 734) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 62) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 62) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 62) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 62) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 734 := by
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

end Chunk0936

namespace Chunk0937

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 735⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 735⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 735⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 735⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 776], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 735⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 784], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 735⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 800], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 735⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 832], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 735⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 776], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 735⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 784], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 735⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 800], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 735⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 832], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 735⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[735]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 735) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 735) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 63) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 63) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 63) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexRight modelLeaf21Length (i := 63) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 735 := by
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

end Chunk0937

namespace Chunk0938

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 776, 240], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 736⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 896], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 736⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 896], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 736⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[736]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 736) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 736) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 64) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 64) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexRight modelSplit21_23Length (i := 64) (by decide)]
  unfold modelSplit23_26
  rw [modelIndexLeft modelLeaf23Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 736 := by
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

end Chunk0938

namespace Chunk0939

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 737⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 737⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 808], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 737⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 737⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 840], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 737⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 737⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 737⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 904], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 737⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 737⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 737⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 737⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 792], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 737⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 808], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 737⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 737⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 840], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 737⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 737⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[737]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 737) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 737) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 65) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 65) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexRight modelSplit21_23Length (i := 65) (by decide)]
  unfold modelSplit23_26
  rw [modelIndexLeft modelLeaf23Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 737 := by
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

end Chunk0939

namespace Chunk0940

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 737⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 904], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 737⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 737⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 737⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 737⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[737]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 737) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 737) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 65) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 65) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexRight modelSplit21_23Length (i := 65) (by decide)]
  unfold modelSplit23_26
  rw [modelIndexLeft modelLeaf23Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 737 := by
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

end Chunk0940

namespace Chunk0941

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 738⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 738⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 738⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 808], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 738⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 840], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 738⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 904], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 738⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 792], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 738⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 808], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 738⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 840], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 738⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 904], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 738⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[738]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 738) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 738) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 66) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 66) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexRight modelSplit21_23Length (i := 66) (by decide)]
  unfold modelSplit23_26
  rw [modelIndexLeft modelLeaf23Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 738 := by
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

end Chunk0941

namespace Chunk0942

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 739⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 739⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 792], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 739⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[739]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 739) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 739) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 67) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 67) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexRight modelSplit21_23Length (i := 67) (by decide)]
  unfold modelSplit23_26
  rw [modelIndexLeft modelLeaf23Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 739 := by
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

end Chunk0942

namespace Chunk0943

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 740⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 740⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 128], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 740⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 816], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 740⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 848], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 740⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 864], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 740⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 912], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 740⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 928], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 740⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 960], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 740⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 816], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 740⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 848], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 740⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 864], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 740⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 912], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 740⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 928], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 740⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 960], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 740⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[740]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 740) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 740) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 68) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 68) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexRight modelSplit21_23Length (i := 68) (by decide)]
  unfold modelSplit23_26
  rw [modelIndexLeft modelLeaf23Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 740 := by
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

end Chunk0943

namespace Chunk0944

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 40]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 40], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 741⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 48], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 741⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 72], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 741⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 80], ⟨#v[0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11]⟩, 741⟩, #v[0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 136], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 741⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 144], ⟨#v[0, 1, 2, 4, 3, 6, 7, 5, 8, 9, 10, 11]⟩, 741⟩, #v[0, 1, 2, 4, 3, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 808], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 741⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 816], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 741⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 840], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 741⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 848], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 741⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 904], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 741⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 912], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 741⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 808], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 741⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 816], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 741⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 840], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 741⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 848], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 741⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[741]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 741) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 741) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 69) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 69) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexRight modelSplit21_23Length (i := 69) (by decide)]
  unfold modelSplit23_26
  rw [modelIndexLeft modelLeaf23Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 741 := by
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

end Chunk0944

namespace Chunk0945

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 40]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 904], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 741⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 912], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 741⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[741]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 741) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 741) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 69) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 69) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexRight modelSplit21_23Length (i := 69) (by decide)]
  unfold modelSplit23_26
  rw [modelIndexLeft modelLeaf23Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 741 := by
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

end Chunk0945

namespace Chunk0946

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 742⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 742⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 742⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 742⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 808], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 742⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 816], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 742⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 792], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 742⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 808], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 742⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 816], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 742⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[742]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 742) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 742) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 70) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 70) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexRight modelSplit21_23Length (i := 70) (by decide)]
  unfold modelSplit23_26
  rw [modelIndexLeft modelLeaf23Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 742 := by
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

end Chunk0946

namespace Chunk0947

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 96]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 96], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 743⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 160], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 743⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 192], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 743⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 864], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 743⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 928], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 743⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 960], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 743⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 864], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 743⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 928], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 743⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 960], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 743⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[743]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 743) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 743) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 71) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 71) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexRight modelSplit21_23Length (i := 71) (by decide)]
  unfold modelSplit23_26
  rw [modelIndexLeft modelLeaf23Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 743 := by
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

end Chunk0947

namespace Chunk0948

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 104]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 104], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 744⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 112], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 744⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 168], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 744⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 176], ⟨#v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]⟩, 744⟩, #v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 200], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 744⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 208], ⟨#v[0, 1, 2, 4, 3, 7, 5, 6, 8, 9, 10, 11]⟩, 744⟩, #v[0, 1, 2, 4, 3, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 840], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 744⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 848], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 744⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 864], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 744⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 904], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 744⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 912], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 744⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 928], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 744⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 840], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 744⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 848], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 744⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 864], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 744⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 904], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 744⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[744]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 744) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 744) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 72) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 72) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexRight modelSplit21_23Length (i := 72) (by decide)]
  unfold modelSplit23_26
  rw [modelIndexLeft modelLeaf23Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 744 := by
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

end Chunk0948

namespace Chunk0949

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 104]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 912], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 744⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 928], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 744⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[744]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 744) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 744) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 72) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 72) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexRight modelSplit21_23Length (i := 72) (by decide)]
  unfold modelSplit23_26
  rw [modelIndexLeft modelLeaf23Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 744 := by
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

end Chunk0949

namespace Chunk0950

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 745⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 745⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 745⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 745⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 808], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 745⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 816], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 745⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 840], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 745⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 848], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 745⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 864], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 745⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 792], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 745⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 808], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 745⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 816], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 745⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 840], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 745⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 848], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 745⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 864], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 745⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[745]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 745) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 745) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 73) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 73) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexRight modelSplit21_23Length (i := 73) (by decide)]
  unfold modelSplit23_26
  rw [modelIndexLeft modelLeaf23Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 745 := by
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

end Chunk0950

namespace Chunk0951

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 224]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 224], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 746⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 960], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 746⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 960], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 746⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[746]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 746) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 746) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 74) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 74) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexRight modelSplit21_23Length (i := 74) (by decide)]
  unfold modelSplit23_26
  rw [modelIndexLeft modelLeaf23Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 746 := by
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

end Chunk0951

namespace Chunk0952

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 232]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 232], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 747⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 792, 240], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 747⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 904], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 747⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 912], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 747⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 928], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 747⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 960], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 747⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 904], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 747⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 912], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 747⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 928], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 747⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 960], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 747⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[747]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 747) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 747) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 75) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 75) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexRight modelSplit21_23Length (i := 75) (by decide)]
  unfold modelSplit23_26
  rw [modelIndexLeft modelLeaf23Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 747 := by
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

end Chunk0952

namespace Chunk0953

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 748⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 748⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 856], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 748⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 872], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 748⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 748⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 920], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 748⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 936], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 748⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 748⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 968], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 748⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 748⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 748⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 824], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 748⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 856], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 748⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 872], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 748⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 748⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 920], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 748⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[748]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 748) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 748) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 76) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 76) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexRight modelSplit21_23Length (i := 76) (by decide)]
  unfold modelSplit23_26
  rw [modelIndexLeft modelLeaf23Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 748 := by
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

end Chunk0953

namespace Chunk0954

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 936], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 748⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 748⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 968], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 748⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 748⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 748⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[748]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 748) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 748) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 76) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 76) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexRight modelSplit21_23Length (i := 76) (by decide)]
  unfold modelSplit23_26
  rw [modelIndexLeft modelLeaf23Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 748 := by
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

end Chunk0954

namespace Chunk0955

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 749⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 749⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 749⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 749⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 856], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 749⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 872], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 749⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 920], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 749⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 936], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 749⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 968], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 749⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 824], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 749⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 856], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 749⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 872], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 749⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 920], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 749⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 936], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 749⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 968], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 749⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[749]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 749) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 749) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 77) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 77) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexRight modelSplit21_23Length (i := 77) (by decide)]
  unfold modelSplit23_26
  rw [modelIndexLeft modelLeaf23Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 749 := by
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

end Chunk0955

namespace Chunk0956

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 750⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 750⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 750⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 750⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 856], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 750⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 920], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 750⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 824], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 750⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 856], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 750⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 920], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 750⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[750]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 750) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 750) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 78) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 78) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexRight modelSplit21_23Length (i := 78) (by decide)]
  unfold modelSplit23_26
  rw [modelIndexLeft modelLeaf23Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 750 := by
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

end Chunk0956

namespace Chunk0957

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 751⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 751⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 824], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 751⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[751]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 751) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 751) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 79) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 79) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexRight modelSplit21_23Length (i := 79) (by decide)]
  unfold modelSplit23_26
  rw [modelIndexLeft modelLeaf23Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 751 := by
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

end Chunk0957

namespace Chunk0958

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 752⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 752⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 880], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 752⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 944], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 752⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 976], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 752⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 992], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 752⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 880], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 752⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 944], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 752⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 976], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 752⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 992], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 752⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[752]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 752) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 752) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 80) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 80) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexRight modelSplit21_23Length (i := 80) (by decide)]
  unfold modelSplit23_26
  rw [modelIndexLeft modelLeaf23Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 752 := by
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

end Chunk0958

namespace Chunk0959

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 72]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 72], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 753⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 80], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 753⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 96], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 753⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 136], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 753⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 144], ⟨#v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]⟩, 753⟩, #v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 824, 160], ⟨#v[0, 1, 2, 4, 5, 3, 7, 6, 8, 9, 10, 11]⟩, 753⟩, #v[0, 1, 2, 5, 3, 4, 7, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 872], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 753⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 880], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 753⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 936], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 753⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 944], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 753⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 968], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 753⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 976], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 753⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 872], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 753⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 880], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 753⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 936], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 753⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 944], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 753⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[753]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 753) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 753) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 81) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 81) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexRight modelSplit21_23Length (i := 81) (by decide)]
  unfold modelSplit23_26
  rw [modelIndexLeft modelLeaf23Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 753 := by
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

end Chunk0959

#print axioms Chunk0936.target_located
#print axioms Chunk0936.route_verified
#print axioms Chunk0937.target_located
#print axioms Chunk0937.route_verified
#print axioms Chunk0938.target_located
#print axioms Chunk0938.route_verified
#print axioms Chunk0939.target_located
#print axioms Chunk0939.route_verified
#print axioms Chunk0940.target_located
#print axioms Chunk0940.route_verified
#print axioms Chunk0941.target_located
#print axioms Chunk0941.route_verified
#print axioms Chunk0942.target_located
#print axioms Chunk0942.route_verified
#print axioms Chunk0943.target_located
#print axioms Chunk0943.route_verified
#print axioms Chunk0944.target_located
#print axioms Chunk0944.route_verified
#print axioms Chunk0945.target_located
#print axioms Chunk0945.route_verified
#print axioms Chunk0946.target_located
#print axioms Chunk0946.route_verified
#print axioms Chunk0947.target_located
#print axioms Chunk0947.route_verified
#print axioms Chunk0948.target_located
#print axioms Chunk0948.route_verified
#print axioms Chunk0949.target_located
#print axioms Chunk0949.route_verified
#print axioms Chunk0950.target_located
#print axioms Chunk0950.route_verified
#print axioms Chunk0951.target_located
#print axioms Chunk0951.route_verified
#print axioms Chunk0952.target_located
#print axioms Chunk0952.route_verified
#print axioms Chunk0953.target_located
#print axioms Chunk0953.route_verified
#print axioms Chunk0954.target_located
#print axioms Chunk0954.route_verified
#print axioms Chunk0955.target_located
#print axioms Chunk0955.route_verified
#print axioms Chunk0956.target_located
#print axioms Chunk0956.route_verified
#print axioms Chunk0957.target_located
#print axioms Chunk0957.route_verified
#print axioms Chunk0958.target_located
#print axioms Chunk0958.route_verified
#print axioms Chunk0959.target_located
#print axioms Chunk0959.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
