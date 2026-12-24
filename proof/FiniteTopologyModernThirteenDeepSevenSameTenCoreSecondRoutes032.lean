module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0768

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 600⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 600⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]⟩, 600⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 952], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]⟩, 600⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 984], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]⟩, 600⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 1000], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]⟩, 600⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 1008], ⟨#v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]⟩, 600⟩, #v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 760], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 600⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 888], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]⟩, 600⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 952], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]⟩, 600⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 984], ⟨#v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]⟩, 600⟩, #v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 1000], ⟨#v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]⟩, 600⟩, #v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 1008], ⟨#v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]⟩, 600⟩, #v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[600]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 600) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 600) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 600) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 280) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 120) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 600 := by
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

end Chunk0768

namespace Chunk0769

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 601⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 601⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]⟩, 601⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 952], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]⟩, 601⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 984], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]⟩, 601⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 1000], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]⟩, 601⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 1008], ⟨#v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]⟩, 601⟩, #v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 1016], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 601⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[601]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 601) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 601) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 601) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 281) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 121) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 601 := by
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

end Chunk0769

namespace Chunk0770

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 1784]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 1784], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 602⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[602]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 602) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 602) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 602) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 282) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 122) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 602 := by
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

end Chunk0770

namespace Chunk0771

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 2042]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 2042], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 603⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 760, 2040], ⟨#v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]⟩, 603⟩, #v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 760], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 603⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 888], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]⟩, 603⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 952], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]⟩, 603⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 984], ⟨#v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]⟩, 603⟩, #v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 1000], ⟨#v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]⟩, 603⟩, #v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 1008], ⟨#v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]⟩, 603⟩, #v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[603]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 603) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 603) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 603) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 283) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 123) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 603 := by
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

end Chunk0771

namespace Chunk0772

def targetRow : Rows := [1016, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 604⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 604⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 604⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[604]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 604) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 604) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 604) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 284) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 124) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 604 := by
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

end Chunk0772

namespace Chunk0773

def targetRow : Rows := [1016, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 605⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 605⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 605⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 605⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 605⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 605⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 605⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 605⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 605⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 605⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 605⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 605⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[605]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 605) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 605) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 605) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 285) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 125) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 605 := by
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

end Chunk0773

namespace Chunk0774

def targetRow : Rows := [1016, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 606⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 606⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 606⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 606⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 606⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 606⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 606⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 606⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 606⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 606⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 606⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 256, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 606⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[606]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 606) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 606) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 606) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 286) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 126) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 606 := by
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

end Chunk0774

namespace Chunk0775

def targetRow : Rows := [1016, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 607⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 1017, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 607⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 1017, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 607⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 1017, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 607⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 1017, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 607⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 1017, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 607⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1016], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 607⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[607]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 607) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 607) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 607) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 287) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 127) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 607 := by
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

end Chunk0775

namespace Chunk0776

def targetRow : Rows := [1016, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1032]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1032], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 608⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 2056, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 608⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 2056, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 608⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[608]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 608) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 608) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 608) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 288) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 128) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexRight modelLeaf18Length (i := 32) (by decide)]
  unfold modelSplit19_21
  rw [modelIndexLeft modelLeaf19Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 608 := by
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

end Chunk0776

namespace Chunk0777

def targetRow : Rows := [1016, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1276]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 1276], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 609⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 1272], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 609⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]), (⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 2300, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 609⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 2300, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 609⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 2300, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 609⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 2300, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 609⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2296, 0, 0, 0, 0, 0, 0, 0, 2300, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 609⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 2300, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 609⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 2300, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 609⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 2300, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 609⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 2300, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 609⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 2300, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 609⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[609]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 609) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 609) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 609) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 289) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 129) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexRight modelLeaf18Length (i := 33) (by decide)]
  unfold modelSplit19_21
  rw [modelIndexLeft modelLeaf19Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 609 := by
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

end Chunk0777

namespace Chunk0778

def targetRow : Rows := [1016, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 2042]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 2042], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 610⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 2040], ⟨#v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]⟩, 610⟩, #v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[3064, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 3065, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 610⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 3065, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 610⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 3065, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 610⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 3065, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 610⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 3065, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 610⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[610]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 610) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 610) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 610) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 290) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 130) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexRight modelLeaf18Length (i := 34) (by decide)]
  unfold modelSplit19_21
  rw [modelIndexLeft modelLeaf19Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 610 := by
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

end Chunk0778

namespace Chunk0779

def targetRow : Rows := [1016, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 611⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 611⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 611⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[611]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 611) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 611) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 611) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 291) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 131) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexRight modelLeaf18Length (i := 35) (by decide)]
  unfold modelSplit19_21
  rw [modelIndexLeft modelLeaf19Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 611 := by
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

end Chunk0779

namespace Chunk0780

def targetRow : Rows := [1016, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 612⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 612⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 612⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 612⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 612⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 612⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 612⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 612⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 612⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 612⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 612⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 612⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 612⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 612⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 612⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[612]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 612) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 612) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 612) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 292) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 132) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexRight modelLeaf18Length (i := 36) (by decide)]
  unfold modelSplit19_21
  rw [modelIndexLeft modelLeaf19Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 612 := by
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

end Chunk0780

namespace Chunk0781

def targetRow : Rows := [1016, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 613⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 613⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 613⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 613⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 613⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 613⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 613⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 613⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 613⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 613⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 613⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 613⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 512, 256], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 613⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[613]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 613) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 613) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 613) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 293) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 133) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexRight modelLeaf18Length (i := 37) (by decide)]
  unfold modelSplit19_21
  rw [modelIndexLeft modelLeaf19Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 613 := by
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

end Chunk0781

namespace Chunk0782

def targetRow : Rows := [1016, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 614⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 614⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 614⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 614⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 614⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 614⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 1017, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 614⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 1016], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 614⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[614]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 614) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 614) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 614) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 294) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 134) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexRight modelLeaf18Length (i := 38) (by decide)]
  unfold modelSplit19_21
  rw [modelIndexLeft modelLeaf19Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 614 := by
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

end Chunk0782

namespace Chunk0783

def targetRow : Rows := [1016, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 1032]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 1032], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 615⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 2056, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 615⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2056, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 615⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[615]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 615) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 615) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 615) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 295) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 135) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexRight modelLeaf18Length (i := 39) (by decide)]
  unfold modelSplit19_21
  rw [modelIndexLeft modelLeaf19Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 615 := by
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

end Chunk0783

namespace Chunk0784

def targetRow : Rows := [1016, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 1532]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 1532], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 616⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 1528], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 616⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 616⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 616⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 616⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 616⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 616⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 616⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 616⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 616⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 616⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 616⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 616⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2556, 256], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 616⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[616]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 616) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 616) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 616) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 296) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 136) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexRight modelLeaf18Length (i := 40) (by decide)]
  unfold modelSplit19_21
  rw [modelIndexLeft modelLeaf19Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 616 := by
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

end Chunk0784

namespace Chunk0785

def targetRow : Rows := [1016, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 2042]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 2042], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 617⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 2040], ⟨#v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]⟩, 617⟩, #v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[3064, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 3065, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 617⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 3065, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 617⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 3065, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 617⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 3065, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 617⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 3065, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 617⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 3065, 256], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 617⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[617]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 617) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 617) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 617) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 297) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 137) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexRight modelLeaf18Length (i := 41) (by decide)]
  unfold modelSplit19_21
  rw [modelIndexLeft modelLeaf19Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 617 := by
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

end Chunk0785

namespace Chunk0786

def targetRow : Rows := [1016, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 618⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 618⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 618⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 618⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[618]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 618) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 618) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 618) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 298) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 138) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexRight modelLeaf18Length (i := 42) (by decide)]
  unfold modelSplit19_21
  rw [modelIndexLeft modelLeaf19Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 618 := by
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

end Chunk0786

namespace Chunk0787

def targetRow : Rows := [1016, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 619⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 619⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 619⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 619⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 619⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 512], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 619⟩, #v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[1016, 3064, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 619⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 619⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 619⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 619⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 619⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 512], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩, 619⟩, #v[0, 1, 2, 9, 3, 4, 5, 6, 7, 8, 11, 10]), (⟨[3064, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 619⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 619⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 619⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 619⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[619]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 619) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 619) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 619) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 299) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 139) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexRight modelLeaf18Length (i := 43) (by decide)]
  unfold modelSplit19_21
  rw [modelIndexLeft modelLeaf19Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 619 := by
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

end Chunk0787

namespace Chunk0788

def targetRow : Rows := [1016, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 619⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 8, 512], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩, 619⟩, #v[1, 0, 2, 9, 3, 4, 5, 6, 7, 8, 11, 10]), (⟨[3064, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[1, 2, 0, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 619⟩, #v[2, 0, 1, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[1, 2, 0, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 619⟩, #v[2, 0, 1, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[1, 2, 0, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 619⟩, #v[2, 0, 1, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[1, 2, 0, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 619⟩, #v[2, 0, 1, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[1, 2, 0, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 619⟩, #v[2, 0, 1, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 8, 512], ⟨#v[1, 2, 0, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩, 619⟩, #v[2, 0, 1, 9, 3, 4, 5, 6, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[619]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 619) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 619) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 619) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 299) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 139) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexRight modelLeaf18Length (i := 43) (by decide)]
  unfold modelSplit19_21
  rw [modelIndexLeft modelLeaf19Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 619 := by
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

end Chunk0788

namespace Chunk0789

def targetRow : Rows := [1016, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 620⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 620⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 620⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 620⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 620⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 620⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 620⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 3064, 0, 0, 0, 0, 0, 0, 0, 1017, 512], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩, 620⟩, #v[0, 1, 2, 9, 3, 4, 5, 6, 7, 8, 11, 10]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 1016], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 620⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[620]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 620) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 620) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 620) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 300) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 140) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexRight modelLeaf18Length (i := 44) (by decide)]
  unfold modelSplit19_21
  rw [modelIndexLeft modelLeaf19Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 620 := by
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

end Chunk0789

namespace Chunk0790

def targetRow : Rows := [1016, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 1032]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 1032], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 621⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 3064, 0, 0, 0, 0, 0, 0, 0, 2056, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 621⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 2056, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 621⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 2056, 8], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 621⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[621]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 621) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 621) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 621) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 301) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 141) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexRight modelLeaf18Length (i := 45) (by decide)]
  unfold modelSplit19_21
  rw [modelIndexLeft modelLeaf19Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 621 := by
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

end Chunk0790

namespace Chunk0791

def targetRow : Rows := [1016, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 2042]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 2042], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 622⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 2044], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 622⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 8, 2040], ⟨#v[0, 2, 11, 3, 4, 5, 6, 7, 8, 9, 10, 1]⟩, 622⟩, #v[0, 11, 1, 3, 4, 5, 6, 7, 8, 9, 10, 2]), (⟨[1016, 4088, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 2040], ⟨#v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]⟩, 622⟩, #v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[3064, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 3065, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 622⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 3065, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 622⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 3065, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 622⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 3065, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 622⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 3065, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 622⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 3065, 256], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 622⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 3064, 0, 0, 0, 0, 0, 0, 0, 3065, 512], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩, 622⟩, #v[1, 0, 2, 9, 3, 4, 5, 6, 7, 8, 11, 10]), (⟨[3064, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 8], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 622⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 16], ⟨#v[1, 2, 0, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 622⟩, #v[2, 0, 1, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 32], ⟨#v[1, 2, 0, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 622⟩, #v[2, 0, 1, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 64], ⟨#v[1, 2, 0, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 622⟩, #v[2, 0, 1, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 1016, 0, 0, 0, 0, 0, 0, 0, 3065, 128], ⟨#v[1, 2, 0, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 622⟩, #v[2, 0, 1, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[622]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 622) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 622) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 622) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 302) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 142) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexRight modelLeaf18Length (i := 46) (by decide)]
  unfold modelSplit19_21
  rw [modelIndexLeft modelLeaf19Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 622 := by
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

end Chunk0791

#print axioms Chunk0768.target_located
#print axioms Chunk0768.route_verified
#print axioms Chunk0769.target_located
#print axioms Chunk0769.route_verified
#print axioms Chunk0770.target_located
#print axioms Chunk0770.route_verified
#print axioms Chunk0771.target_located
#print axioms Chunk0771.route_verified
#print axioms Chunk0772.target_located
#print axioms Chunk0772.route_verified
#print axioms Chunk0773.target_located
#print axioms Chunk0773.route_verified
#print axioms Chunk0774.target_located
#print axioms Chunk0774.route_verified
#print axioms Chunk0775.target_located
#print axioms Chunk0775.route_verified
#print axioms Chunk0776.target_located
#print axioms Chunk0776.route_verified
#print axioms Chunk0777.target_located
#print axioms Chunk0777.route_verified
#print axioms Chunk0778.target_located
#print axioms Chunk0778.route_verified
#print axioms Chunk0779.target_located
#print axioms Chunk0779.route_verified
#print axioms Chunk0780.target_located
#print axioms Chunk0780.route_verified
#print axioms Chunk0781.target_located
#print axioms Chunk0781.route_verified
#print axioms Chunk0782.target_located
#print axioms Chunk0782.route_verified
#print axioms Chunk0783.target_located
#print axioms Chunk0783.route_verified
#print axioms Chunk0784.target_located
#print axioms Chunk0784.route_verified
#print axioms Chunk0785.target_located
#print axioms Chunk0785.route_verified
#print axioms Chunk0786.target_located
#print axioms Chunk0786.route_verified
#print axioms Chunk0787.target_located
#print axioms Chunk0787.route_verified
#print axioms Chunk0788.target_located
#print axioms Chunk0788.route_verified
#print axioms Chunk0789.target_located
#print axioms Chunk0789.route_verified
#print axioms Chunk0790.target_located
#print axioms Chunk0790.route_verified
#print axioms Chunk0791.target_located
#print axioms Chunk0791.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
