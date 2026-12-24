module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0840

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 120, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 120, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 664⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 664⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 240], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 664⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[664]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 664) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 664) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 664) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 344) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 184) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexRight modelLeaf18Length (i := 88) (by decide)]
  unfold modelSplit19_21
  rw [modelIndexRight modelLeaf19Length (i := 56) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 664 := by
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

end Chunk0840

namespace Chunk0841

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 120, 136]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 120, 136], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 665⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 120, 144], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 665⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 120, 160], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 665⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 120, 192], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 665⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 665⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 665⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 232], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 665⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 240], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 665⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[665]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 665) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 665) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 665) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 345) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 185) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexRight modelLeaf18Length (i := 89) (by decide)]
  unfold modelSplit19_21
  rw [modelIndexRight modelLeaf19Length (i := 57) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 665 := by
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

end Chunk0841

namespace Chunk0842

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 120, 152]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 120, 152], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 666⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 120, 168], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 666⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 120, 176], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 666⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 120, 200], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 666⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 120, 208], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 666⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 120, 224], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 666⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 666⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 666⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 666⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 216], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 666⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 232], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 666⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 240], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 666⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[666]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 666) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 666) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 666) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 346) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 186) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexRight modelLeaf18Length (i := 90) (by decide)]
  unfold modelSplit19_21
  rw [modelIndexRight modelLeaf19Length (i := 58) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 666 := by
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

end Chunk0842

namespace Chunk0843

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 120, 184]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 120, 184], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 667⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 120, 216], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 667⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 120, 232], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 667⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 120, 240], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 667⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 667⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 667⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 667⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 667⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 184], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 667⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 216], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 667⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 232], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 667⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 240], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 667⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[667]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 667) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 667) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 667) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 347) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 187) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexRight modelLeaf18Length (i := 91) (by decide)]
  unfold modelSplit19_21
  rw [modelIndexRight modelLeaf19Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 667 := by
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

end Chunk0843

namespace Chunk0844

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 668⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 668⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 248], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 668⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[668]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 668) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 668) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 668) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 348) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 188) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexRight modelLeaf18Length (i := 92) (by decide)]
  unfold modelSplit19_21
  rw [modelIndexRight modelLeaf19Length (i := 60) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 668 := by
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

end Chunk0844

namespace Chunk0845

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 669⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 669⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 669⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 669⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 669⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 669⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 248], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 669⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[669]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 669) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 669) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 669) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 349) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 189) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexRight modelLeaf18Length (i := 93) (by decide)]
  unfold modelSplit19_21
  rw [modelIndexRight modelLeaf19Length (i := 61) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 669 := by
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

end Chunk0845

namespace Chunk0846

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 670⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 670⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 670⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 670⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 80], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 670⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 96], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 670⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 670⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 144], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 670⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 160], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 670⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 192], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 670⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 670⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 248], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 670⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[670]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 670) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 670) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 670) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 350) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 190) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexRight modelLeaf18Length (i := 94) (by decide)]
  unfold modelSplit19_21
  rw [modelIndexRight modelLeaf19Length (i := 62) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 670 := by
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

end Chunk0846

namespace Chunk0847

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 671⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 671⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 671⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 671⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 671⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 671⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 671⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 671⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 671⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 671⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 671⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 248], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 671⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[671]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 671) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 671) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 671) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 351) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 191) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexRight modelLeaf18Length (i := 95) (by decide)]
  unfold modelSplit19_21
  rw [modelIndexRight modelLeaf19Length (i := 63) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 671 := by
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

end Chunk0847

namespace Chunk0848

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 672⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 672⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 672⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 672⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 248, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 672⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 672⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 248], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 672⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[672]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 672) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 672) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 0) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 0) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 0) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 672 := by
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

end Chunk0848

namespace Chunk0849

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 673⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 673⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 673⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 673⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 673⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[673]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 673) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 673) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 1) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 1) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 1) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 673 := by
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

end Chunk0849

namespace Chunk0850

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 674⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 674⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 674⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 674⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 674⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 674⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 674⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 674⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 674⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[674]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 674) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 674) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 2) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 2) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 2) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 674 := by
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

end Chunk0850

namespace Chunk0851

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 675⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 675⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 675⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 675⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 80], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 675⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 96], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 675⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 675⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 144], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 675⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 160], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 675⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 192], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 675⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 675⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 675⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 256], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 675⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 675⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[675]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 675) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 675) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 3) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 3) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 3) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 675 := by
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

end Chunk0851

namespace Chunk0852

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 676⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 676⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 676⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 676⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 676⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 676⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 676⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 676⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 676⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 676⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 676⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 676⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 256], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 676⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 676⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[676]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 676) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 676) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 4) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 4) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 4) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 676 := by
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

end Chunk0852

namespace Chunk0853

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 677⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 677⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 677⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 677⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 677⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 677⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 677⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 256], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 677⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 120, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 677⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[677]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 677) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 677) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 5) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 5) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 5) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 677 := by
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

end Chunk0853

namespace Chunk0854

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 678⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 678⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 678⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 678⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 678⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 678⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 678⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 678⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 678⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 678⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 678⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 264], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 678⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 678⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 678⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 678⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 678⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[678]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 678) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 678) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 6) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 6) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 6) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 678 := by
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

end Chunk0854

namespace Chunk0855

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 678⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 678⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 678⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 678⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 678⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[678]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 678) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 678) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 6) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 6) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 6) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 678 := by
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

end Chunk0855

namespace Chunk0856

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 679⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 679⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 679⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 264], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 679⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 679⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[679]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 679) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 679) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 7) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 7) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 7) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 679 := by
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

end Chunk0856

namespace Chunk0857

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 680⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 680⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 680⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 680⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 272], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 680⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 288], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 680⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 320], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 680⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 384], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 680⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 680⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 680⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 680⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 640], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 680⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 272], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 680⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 288], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 680⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 320], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 680⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 384], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 680⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[680]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 680) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 680) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 8) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 8) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 8) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 680 := by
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

end Chunk0857

namespace Chunk0858

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 528], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 680⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 544], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 680⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 576], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 680⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 640], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 680⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[680]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 680) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 680) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 8) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 8) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 8) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 680 := by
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

end Chunk0858

namespace Chunk0859

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 681⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 681⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 681⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 681⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 681⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 272], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 681⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 681⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 681⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 264], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 681⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 272], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 681⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 681⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 528], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 681⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[681]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 681) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 681) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 9) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 9) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 9) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 681 := by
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

end Chunk0859

namespace Chunk0860

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 48], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 682⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 80], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 682⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 96], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 682⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 144], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 682⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 160], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 682⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 192], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 682⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 288], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 682⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 320], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 682⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 384], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 682⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 682⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 682⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 640], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 682⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 288], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 682⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 320], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 682⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 384], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 682⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 544], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 682⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[682]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 682) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 682) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 10) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 10) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 10) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 682 := by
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

end Chunk0860

namespace Chunk0861

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 576], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 9, 8, 11, 10]⟩, 682⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 24, 640], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 9, 8, 11, 10]⟩, 682⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[682]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 682) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 682) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 10) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 10) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 10) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 682 := by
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

end Chunk0861

namespace Chunk0862

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 683⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 683⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 683⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 683⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 683⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 683⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 683⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 272], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 683⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 288], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 683⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 683⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 683⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]), (⟨[1016, 3064, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 683⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 264], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 683⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 272], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 683⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 288], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 683⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10]⟩, 683⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[683]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 683) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 683) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 11) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 11) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 11) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 683 := by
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

end Chunk0862

namespace Chunk0863

def targetRow : Rows := [1016, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 264, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 528], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]⟩, 683⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 11, 10]), (⟨[3064, 1016, 1272, 0, 0, 0, 0, 0, 0, 0, 56, 544], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 9, 8, 11, 10]⟩, 683⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[683]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 683) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 683) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 11) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexLeft modelSplit21_26Length (i := 11) (by decide)]
  unfold modelSplit21_26
  rw [modelIndexLeft modelSplit21_23Length (i := 11) (by decide)]
  unfold modelSplit21_23
  rw [modelIndexLeft modelLeaf21Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 683 := by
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

end Chunk0863

#print axioms Chunk0840.target_located
#print axioms Chunk0840.route_verified
#print axioms Chunk0841.target_located
#print axioms Chunk0841.route_verified
#print axioms Chunk0842.target_located
#print axioms Chunk0842.route_verified
#print axioms Chunk0843.target_located
#print axioms Chunk0843.route_verified
#print axioms Chunk0844.target_located
#print axioms Chunk0844.route_verified
#print axioms Chunk0845.target_located
#print axioms Chunk0845.route_verified
#print axioms Chunk0846.target_located
#print axioms Chunk0846.route_verified
#print axioms Chunk0847.target_located
#print axioms Chunk0847.route_verified
#print axioms Chunk0848.target_located
#print axioms Chunk0848.route_verified
#print axioms Chunk0849.target_located
#print axioms Chunk0849.route_verified
#print axioms Chunk0850.target_located
#print axioms Chunk0850.route_verified
#print axioms Chunk0851.target_located
#print axioms Chunk0851.route_verified
#print axioms Chunk0852.target_located
#print axioms Chunk0852.route_verified
#print axioms Chunk0853.target_located
#print axioms Chunk0853.route_verified
#print axioms Chunk0854.target_located
#print axioms Chunk0854.route_verified
#print axioms Chunk0855.target_located
#print axioms Chunk0855.route_verified
#print axioms Chunk0856.target_located
#print axioms Chunk0856.route_verified
#print axioms Chunk0857.target_located
#print axioms Chunk0857.route_verified
#print axioms Chunk0858.target_located
#print axioms Chunk0858.route_verified
#print axioms Chunk0859.target_located
#print axioms Chunk0859.route_verified
#print axioms Chunk0860.target_located
#print axioms Chunk0860.route_verified
#print axioms Chunk0861.target_located
#print axioms Chunk0861.route_verified
#print axioms Chunk0862.target_located
#print axioms Chunk0862.route_verified
#print axioms Chunk0863.target_located
#print axioms Chunk0863.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
