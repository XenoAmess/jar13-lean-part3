module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk3168

def targetRow : Rows := [3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 760]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2606⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2606⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 952], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2606⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 984], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2606⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 1000], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 2606⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 760, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2606⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 760, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2606⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 760, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2606⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 760, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2606⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 760, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2606⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2606]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2606) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1262) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 590) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 270) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 110) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2606 := by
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

end Chunk3168

namespace Chunk3169

def targetRow : Rows := [3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 1008]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 1008], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2607⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 760, 256], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2607⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2607]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2607) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1263) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 591) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 271) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 111) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2607 := by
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

end Chunk3169

namespace Chunk3170

def targetRow : Rows := [3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2608⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 8], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2608⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 2, 0, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2608⟩, #v[2, 0, 1, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 2, 0, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2608⟩, #v[2, 0, 1, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 2, 0, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2608⟩, #v[2, 0, 1, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 2, 0, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2608⟩, #v[2, 0, 1, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 2, 0, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2608⟩, #v[2, 0, 1, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 2, 0, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩, 2608⟩, #v[2, 0, 1, 9, 3, 4, 5, 6, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2608]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2608) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1264) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 592) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 272) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 112) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2608 := by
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

end Chunk3170

namespace Chunk3171

def targetRow : Rows := [3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2609⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2609⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2609]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2609) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1265) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 593) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 273) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 113) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2609 := by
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

end Chunk3171

namespace Chunk3172

def targetRow : Rows := [3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2610⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2610⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2610⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2610⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 2610⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 512], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 2610⟩, #v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[1, 2, 0, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2610⟩, #v[2, 0, 1, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[1, 2, 0, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2610⟩, #v[2, 0, 1, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[1, 2, 0, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2610⟩, #v[2, 0, 1, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[1, 2, 0, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2610⟩, #v[2, 0, 1, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 256], ⟨#v[1, 2, 0, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2610⟩, #v[2, 0, 1, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 512], ⟨#v[1, 2, 0, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩, 2610⟩, #v[2, 0, 1, 9, 3, 4, 5, 6, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2610]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2610) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1266) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 594) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 274) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 114) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2610 := by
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

end Chunk3172

namespace Chunk3173

def targetRow : Rows := [3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2611⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2611⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2611⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2611⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 264], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 2611⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 520], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 2611⟩, #v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 8], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2611⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 16], ⟨#v[1, 2, 0, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2611⟩, #v[2, 0, 1, 4, 3, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2611]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2611) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1267) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 595) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 275) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 115) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2611 := by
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

end Chunk3173

namespace Chunk3174

def targetRow : Rows := [3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 48], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2612⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 80], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2612⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 96], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2612⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 144], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2612⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 160], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 2612⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 192], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 2612⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 272], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2612⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 288], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 2612⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 320], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 2612⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 384], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 2612⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 528], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 2612⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 544], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 9, 5, 10, 11]⟩, 2612⟩, #v[0, 1, 2, 3, 5, 9, 4, 6, 7, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 576], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 9, 5, 10, 11]⟩, 2612⟩, #v[0, 1, 2, 3, 6, 9, 4, 5, 7, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 640], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 9, 5, 10, 11]⟩, 2612⟩, #v[0, 1, 2, 3, 7, 9, 4, 5, 6, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 768], ⟨#v[0, 1, 2, 3, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 2612⟩, #v[0, 1, 2, 3, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 32], ⟨#v[1, 2, 0, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2612⟩, #v[2, 0, 1, 5, 3, 4, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2612]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2612) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1268) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 596) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 276) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 116) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2612 := by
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

end Chunk3174

namespace Chunk3175

def targetRow : Rows := [3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 64], ⟨#v[1, 2, 0, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2612⟩, #v[2, 0, 1, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 128], ⟨#v[1, 2, 0, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2612⟩, #v[2, 0, 1, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 256], ⟨#v[1, 2, 0, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2612⟩, #v[2, 0, 1, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 24, 512], ⟨#v[1, 2, 0, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩, 2612⟩, #v[2, 0, 1, 9, 3, 4, 5, 6, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2612]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2612) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1268) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 596) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 276) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 116) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2612 := by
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

end Chunk3175

namespace Chunk3176

def targetRow : Rows := [3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2613⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2613⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2613⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2613⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 2613⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 2613⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 280], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2613⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 296], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 2613⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 328], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 2613⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 392], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 2613⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 536], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 2613⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 552], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 9, 5, 10, 11]⟩, 2613⟩, #v[0, 1, 2, 3, 5, 9, 4, 6, 7, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 584], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 9, 5, 10, 11]⟩, 2613⟩, #v[0, 1, 2, 3, 6, 9, 4, 5, 7, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 648], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 9, 5, 10, 11]⟩, 2613⟩, #v[0, 1, 2, 3, 7, 9, 4, 5, 6, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 776], ⟨#v[0, 1, 2, 3, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 2613⟩, #v[0, 1, 2, 3, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 8], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2613⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2613]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2613) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1269) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 597) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 277) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 117) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2613 := by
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

end Chunk3176

namespace Chunk3177

def targetRow : Rows := [3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 16], ⟨#v[1, 2, 0, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2613⟩, #v[2, 0, 1, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 32], ⟨#v[1, 2, 0, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2613⟩, #v[2, 0, 1, 5, 3, 4, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2613]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2613) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1269) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 597) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 277) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 117) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2613 := by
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

end Chunk3177

namespace Chunk3178

def targetRow : Rows := [3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 112], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2614⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 176], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2614⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 208], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2614⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 224], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2614⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 304], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2614⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 336], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 2614⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 352], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 2614⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 400], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 2614⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 416], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 2614⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 448], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 2614⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 560], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 2614⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 592], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10, 11]⟩, 2614⟩, #v[0, 1, 2, 3, 4, 6, 9, 5, 7, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 608], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 9, 6, 10, 11]⟩, 2614⟩, #v[0, 1, 2, 3, 5, 6, 9, 4, 7, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 656], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10, 11]⟩, 2614⟩, #v[0, 1, 2, 3, 4, 7, 9, 5, 6, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 672], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 9, 6, 10, 11]⟩, 2614⟩, #v[0, 1, 2, 3, 5, 7, 9, 4, 6, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 704], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 9, 6, 10, 11]⟩, 2614⟩, #v[0, 1, 2, 3, 6, 7, 9, 4, 5, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2614]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2614) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1270) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 598) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 278) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 118) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2614 := by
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

end Chunk3178

namespace Chunk3179

def targetRow : Rows := [3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 784], ⟨#v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]⟩, 2614⟩, #v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 800], ⟨#v[0, 1, 2, 3, 7, 4, 8, 9, 5, 6, 10, 11]⟩, 2614⟩, #v[0, 1, 2, 3, 5, 8, 9, 4, 6, 7, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 832], ⟨#v[0, 1, 2, 3, 7, 8, 4, 9, 5, 6, 10, 11]⟩, 2614⟩, #v[0, 1, 2, 3, 6, 8, 9, 4, 5, 7, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 896], ⟨#v[0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11]⟩, 2614⟩, #v[0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 64], ⟨#v[1, 2, 0, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2614⟩, #v[2, 0, 1, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 128], ⟨#v[1, 2, 0, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2614⟩, #v[2, 0, 1, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 256], ⟨#v[1, 2, 0, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2614⟩, #v[2, 0, 1, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 56, 512], ⟨#v[1, 2, 0, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩, 2614⟩, #v[2, 0, 1, 9, 3, 4, 5, 6, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2614]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2614) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1270) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 598) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 278) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 118) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2614 := by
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

end Chunk3179

namespace Chunk3180

def targetRow : Rows := [3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2615⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2615⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2615⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2615⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 312], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2615⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 344], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 2615⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 360], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 2615⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 408], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 2615⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 424], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 2615⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 456], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 2615⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 568], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 2615⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 600], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10, 11]⟩, 2615⟩, #v[0, 1, 2, 3, 4, 6, 9, 5, 7, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 616], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 9, 6, 10, 11]⟩, 2615⟩, #v[0, 1, 2, 3, 5, 6, 9, 4, 7, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 664], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10, 11]⟩, 2615⟩, #v[0, 1, 2, 3, 4, 7, 9, 5, 6, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 680], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 9, 6, 10, 11]⟩, 2615⟩, #v[0, 1, 2, 3, 5, 7, 9, 4, 6, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 712], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 9, 6, 10, 11]⟩, 2615⟩, #v[0, 1, 2, 3, 6, 7, 9, 4, 5, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2615]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2615) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1271) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 599) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 279) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 119) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2615 := by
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

end Chunk3180

namespace Chunk3181

def targetRow : Rows := [3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 792], ⟨#v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]⟩, 2615⟩, #v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 808], ⟨#v[0, 1, 2, 3, 7, 4, 8, 9, 5, 6, 10, 11]⟩, 2615⟩, #v[0, 1, 2, 3, 5, 8, 9, 4, 6, 7, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 840], ⟨#v[0, 1, 2, 3, 7, 8, 4, 9, 5, 6, 10, 11]⟩, 2615⟩, #v[0, 1, 2, 3, 6, 8, 9, 4, 5, 7, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 904], ⟨#v[0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11]⟩, 2615⟩, #v[0, 1, 2, 3, 7, 8, 9, 4, 5, 6, 10, 11]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 8], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2615⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 16], ⟨#v[1, 2, 0, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2615⟩, #v[2, 0, 1, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 32], ⟨#v[1, 2, 0, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2615⟩, #v[2, 0, 1, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 64], ⟨#v[1, 2, 0, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2615⟩, #v[2, 0, 1, 6, 3, 4, 5, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2615]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2615) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1271) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 599) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 279) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 119) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2615 := by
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

end Chunk3181

namespace Chunk3182

def targetRow : Rows := [3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 240], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2616⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 368], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2616⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 432], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2616⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 464], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2616⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 480], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 2616⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 624], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 2616⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 688], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 2616⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 720], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10, 11]⟩, 2616⟩, #v[0, 1, 2, 3, 4, 6, 7, 9, 5, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 736], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 9, 7, 10, 11]⟩, 2616⟩, #v[0, 1, 2, 3, 5, 6, 7, 9, 4, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 816], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 2616⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 848], ⟨#v[0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10, 11]⟩, 2616⟩, #v[0, 1, 2, 3, 4, 6, 8, 9, 5, 7, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 864], ⟨#v[0, 1, 2, 3, 8, 4, 5, 9, 6, 7, 10, 11]⟩, 2616⟩, #v[0, 1, 2, 3, 5, 6, 8, 9, 4, 7, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 912], ⟨#v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]⟩, 2616⟩, #v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 928], ⟨#v[0, 1, 2, 3, 8, 4, 9, 5, 6, 7, 10, 11]⟩, 2616⟩, #v[0, 1, 2, 3, 5, 7, 8, 9, 4, 6, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 960], ⟨#v[0, 1, 2, 3, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 2616⟩, #v[0, 1, 2, 3, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 128], ⟨#v[1, 2, 0, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2616⟩, #v[2, 0, 1, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2616]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2616) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1272) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 600) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 280) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 120) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2616 := by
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

end Chunk3182

namespace Chunk3183

def targetRow : Rows := [3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 256], ⟨#v[1, 2, 0, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2616⟩, #v[2, 0, 1, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 120, 512], ⟨#v[1, 2, 0, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩, 2616⟩, #v[2, 0, 1, 9, 3, 4, 5, 6, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2616]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2616) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1272) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 600) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 280) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 120) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2616 := by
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

end Chunk3183

namespace Chunk3184

def targetRow : Rows := [3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2617⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2617⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 440], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2617⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 472], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2617⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 488], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 2617⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 2617⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 696], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 2617⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 728], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10, 11]⟩, 2617⟩, #v[0, 1, 2, 3, 4, 6, 7, 9, 5, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 744], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 9, 7, 10, 11]⟩, 2617⟩, #v[0, 1, 2, 3, 5, 6, 7, 9, 4, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 824], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 2617⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 856], ⟨#v[0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10, 11]⟩, 2617⟩, #v[0, 1, 2, 3, 4, 6, 8, 9, 5, 7, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 872], ⟨#v[0, 1, 2, 3, 8, 4, 5, 9, 6, 7, 10, 11]⟩, 2617⟩, #v[0, 1, 2, 3, 5, 6, 8, 9, 4, 7, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 920], ⟨#v[0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10, 11]⟩, 2617⟩, #v[0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 936], ⟨#v[0, 1, 2, 3, 8, 4, 9, 5, 6, 7, 10, 11]⟩, 2617⟩, #v[0, 1, 2, 3, 5, 7, 8, 9, 4, 6, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 968], ⟨#v[0, 1, 2, 3, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 2617⟩, #v[0, 1, 2, 3, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 8], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2617⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2617]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2617) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1273) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 601) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 281) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 121) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2617 := by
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

end Chunk3184

namespace Chunk3185

def targetRow : Rows := [3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 16], ⟨#v[1, 2, 0, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2617⟩, #v[2, 0, 1, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 32], ⟨#v[1, 2, 0, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2617⟩, #v[2, 0, 1, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 64], ⟨#v[1, 2, 0, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2617⟩, #v[2, 0, 1, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 128], ⟨#v[1, 2, 0, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2617⟩, #v[2, 0, 1, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2617]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2617) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1273) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 601) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 281) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 121) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2617 := by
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

end Chunk3185

namespace Chunk3186

def targetRow : Rows := [3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 496]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 496], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2618⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 752], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2618⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 880], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 2618⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 944], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 2618⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 976], ⟨#v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]⟩, 2618⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 992], ⟨#v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11]⟩, 2618⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 256], ⟨#v[1, 2, 0, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2618⟩, #v[2, 0, 1, 8, 3, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 248, 512], ⟨#v[1, 2, 0, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩, 2618⟩, #v[2, 0, 1, 9, 3, 4, 5, 6, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2618]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2618) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1274) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 602) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 282) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 122) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2618 := by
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

end Chunk3186

namespace Chunk3187

def targetRow : Rows := [3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 504]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2619⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2619⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 2619⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 952], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 2619⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 984], ⟨#v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]⟩, 2619⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]), (⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 1000], ⟨#v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11]⟩, 2619⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 8], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2619⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 16], ⟨#v[1, 2, 0, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2619⟩, #v[2, 0, 1, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 32], ⟨#v[1, 2, 0, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2619⟩, #v[2, 0, 1, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 64], ⟨#v[1, 2, 0, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2619⟩, #v[2, 0, 1, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 128], ⟨#v[1, 2, 0, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2619⟩, #v[2, 0, 1, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 256], ⟨#v[1, 2, 0, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2619⟩, #v[2, 0, 1, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2619]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2619) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1275) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 603) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 283) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 123) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2619 := by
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

end Chunk3187

namespace Chunk3188

def targetRow : Rows := [3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 1008]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 8, 1008], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2620⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 3064, 2040, 0, 0, 0, 0, 0, 0, 0, 504, 512], ⟨#v[1, 2, 0, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩, 2620⟩, #v[2, 0, 1, 9, 3, 4, 5, 6, 7, 8, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2620]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2620) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1276) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 604) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 284) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 124) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2620 := by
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

end Chunk3188

namespace Chunk3189

def targetRow : Rows := [3064, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2621⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2621]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2621) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1277) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 605) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 285) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 125) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2621 := by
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

end Chunk3189

namespace Chunk3190

def targetRow : Rows := [3064, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2622⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2622⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2622⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 3320, 0, 0, 0, 0, 0, 0, 0, 8, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2622⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2622]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2622) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1278) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 606) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 286) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 126) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2622 := by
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

end Chunk3190

namespace Chunk3191

def targetRow : Rows := [3064, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 3576, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2623⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2623]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2623) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1279) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 607) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 287) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexRight modelSplit78_81Length (i := 127) (by decide)]
  unfold modelSplit81_84
  rw [modelIndexLeft modelLeaf81Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2623 := by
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

end Chunk3191

#print axioms Chunk3168.target_located
#print axioms Chunk3168.route_verified
#print axioms Chunk3169.target_located
#print axioms Chunk3169.route_verified
#print axioms Chunk3170.target_located
#print axioms Chunk3170.route_verified
#print axioms Chunk3171.target_located
#print axioms Chunk3171.route_verified
#print axioms Chunk3172.target_located
#print axioms Chunk3172.route_verified
#print axioms Chunk3173.target_located
#print axioms Chunk3173.route_verified
#print axioms Chunk3174.target_located
#print axioms Chunk3174.route_verified
#print axioms Chunk3175.target_located
#print axioms Chunk3175.route_verified
#print axioms Chunk3176.target_located
#print axioms Chunk3176.route_verified
#print axioms Chunk3177.target_located
#print axioms Chunk3177.route_verified
#print axioms Chunk3178.target_located
#print axioms Chunk3178.route_verified
#print axioms Chunk3179.target_located
#print axioms Chunk3179.route_verified
#print axioms Chunk3180.target_located
#print axioms Chunk3180.route_verified
#print axioms Chunk3181.target_located
#print axioms Chunk3181.route_verified
#print axioms Chunk3182.target_located
#print axioms Chunk3182.route_verified
#print axioms Chunk3183.target_located
#print axioms Chunk3183.route_verified
#print axioms Chunk3184.target_located
#print axioms Chunk3184.route_verified
#print axioms Chunk3185.target_located
#print axioms Chunk3185.route_verified
#print axioms Chunk3186.target_located
#print axioms Chunk3186.route_verified
#print axioms Chunk3187.target_located
#print axioms Chunk3187.route_verified
#print axioms Chunk3188.target_located
#print axioms Chunk3188.route_verified
#print axioms Chunk3189.target_located
#print axioms Chunk3189.route_verified
#print axioms Chunk3190.target_located
#print axioms Chunk3190.route_verified
#print axioms Chunk3191.target_located
#print axioms Chunk3191.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
