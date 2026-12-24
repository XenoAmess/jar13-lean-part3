module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk1128

def targetRow : Rows := [1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 224]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 224], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 871⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 352], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 871⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 416], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 871⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 448], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 871⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 704], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 871⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 832], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 871⟩, #v[0, 1, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 896], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 871⟩, #v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 871⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 832], ⟨#v[1, 0, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 871⟩, #v[1, 0, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 896], ⟨#v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 871⟩, #v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[871]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 871) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 871) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 199) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 199) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexLeft modelSplit26_28Length (i := 39) (by decide)]
  unfold modelSplit26_28
  rw [modelIndexRight modelLeaf26Length (i := 39) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 871 := by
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

end Chunk1128

namespace Chunk1129

def targetRow : Rows := [1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 232]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 232], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 872⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 240], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 872⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 360], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 872⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 368], ⟨#v[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 11]⟩, 872⟩, #v[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 424], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 872⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 432], ⟨#v[0, 1, 2, 4, 3, 5, 8, 6, 7, 9, 10, 11]⟩, 872⟩, #v[0, 1, 2, 4, 3, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 456], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 872⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 464], ⟨#v[0, 1, 2, 4, 3, 8, 5, 6, 7, 9, 10, 11]⟩, 872⟩, #v[0, 1, 2, 4, 3, 6, 7, 8, 5, 9, 10, 11]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 872⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 656], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 872⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 672], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 872⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 704], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 872⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 776], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 872⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 784], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 872⟩, #v[0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 800], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 872⟩, #v[0, 1, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 832], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 872⟩, #v[0, 1, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[872]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 872) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 872) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 200) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 200) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexLeft modelSplit26_28Length (i := 40) (by decide)]
  unfold modelSplit26_28
  rw [modelIndexRight modelLeaf26Length (i := 40) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 872 := by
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

end Chunk1129

namespace Chunk1130

def targetRow : Rows := [1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 232]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 648], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 872⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 656], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 872⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 672], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 872⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 872⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 776], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 872⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 784], ⟨#v[1, 0, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 872⟩, #v[1, 0, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 800], ⟨#v[1, 0, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 872⟩, #v[1, 0, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 832], ⟨#v[1, 0, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 872⟩, #v[1, 0, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[872]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 872) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 872) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 200) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 200) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexLeft modelSplit26_28Length (i := 40) (by decide)]
  unfold modelSplit26_28
  rw [modelIndexRight modelLeaf26Length (i := 40) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 872 := by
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

end Chunk1130

namespace Chunk1131

def targetRow : Rows := [1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 873⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 873⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 440], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 873⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 472], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 873⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 873⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 873⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 560], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 873⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 873⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 592], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 873⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 608], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 873⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 873⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 656], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 873⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 672], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 873⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 704], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 873⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 873⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 552], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 873⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[873]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 873) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 873) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 201) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 201) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexLeft modelSplit26_28Length (i := 41) (by decide)]
  unfold modelSplit26_28
  rw [modelIndexRight modelLeaf26Length (i := 41) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 873 := by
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

end Chunk1131

namespace Chunk1132

def targetRow : Rows := [1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 560], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 873⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 584], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 873⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 592], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 873⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 608], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 873⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 648], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 873⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 656], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 873⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 672], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 873⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 873⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[873]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 873) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 873) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 201) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 201) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexLeft modelSplit26_28Length (i := 41) (by decide)]
  unfold modelSplit26_28
  rw [modelIndexRight modelLeaf26Length (i := 41) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 873 := by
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

end Chunk1132

namespace Chunk1133

def targetRow : Rows := [1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 480]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 480], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 874⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 896], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 874⟩, #v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 896], ⟨#v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 874⟩, #v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[874]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 874) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 874) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 202) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 202) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexLeft modelSplit26_28Length (i := 42) (by decide)]
  unfold modelSplit26_28
  rw [modelIndexRight modelLeaf26Length (i := 42) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 874 := by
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

end Chunk1133

namespace Chunk1134

def targetRow : Rows := [1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 488]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 488], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 875⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 536, 496], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 875⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 776], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 875⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 784], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 875⟩, #v[0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 800], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 875⟩, #v[0, 1, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 832], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 875⟩, #v[0, 1, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 896], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 875⟩, #v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 776], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 875⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 784], ⟨#v[1, 0, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 875⟩, #v[1, 0, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 800], ⟨#v[1, 0, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 875⟩, #v[1, 0, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 832], ⟨#v[1, 0, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 875⟩, #v[1, 0, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 248, 896], ⟨#v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 875⟩, #v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[875]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 875) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 875) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 203) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 203) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexLeft modelSplit26_28Length (i := 43) (by decide)]
  unfold modelSplit26_28
  rw [modelIndexRight modelLeaf26Length (i := 43) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 875 := by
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

end Chunk1134

namespace Chunk1135

def targetRow : Rows := [1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 876⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 876⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 876⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 876⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 876⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 876⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 680], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 876⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 876⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 712], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 876⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 876⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 876⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 792], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 876⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 808], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 876⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 876⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 840], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 876⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 876⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[876]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 876) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 876) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 204) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 204) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexLeft modelSplit26_28Length (i := 44) (by decide)]
  unfold modelSplit26_28
  rw [modelIndexRight modelLeaf26Length (i := 44) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 876 := by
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

end Chunk1135

namespace Chunk1136

def targetRow : Rows := [1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 876⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 904], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 876⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 876⟩, #v[0, 1, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 876⟩, #v[0, 1, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 876⟩, #v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 568], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 876⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 600], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 876⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 616], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 876⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 876⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 664], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 876⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 680], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 876⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 876⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 712], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 876⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 876⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 876⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 792], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 876⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[876]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 876) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 876) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 204) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 204) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexLeft modelSplit26_28Length (i := 44) (by decide)]
  unfold modelSplit26_28
  rw [modelIndexRight modelLeaf26Length (i := 44) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 876 := by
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

end Chunk1136

namespace Chunk1137

def targetRow : Rows := [1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 808], ⟨#v[1, 0, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 876⟩, #v[1, 0, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[1, 0, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 876⟩, #v[1, 0, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 840], ⟨#v[1, 0, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 876⟩, #v[1, 0, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[1, 0, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 876⟩, #v[1, 0, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[1, 0, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 876⟩, #v[1, 0, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 904], ⟨#v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 876⟩, #v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[1, 0, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 876⟩, #v[1, 0, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[1, 0, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 876⟩, #v[1, 0, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 876⟩, #v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[876]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 876) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 876) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 204) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 204) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexLeft modelSplit26_28Length (i := 44) (by decide)]
  unfold modelSplit26_28
  rw [modelIndexRight modelLeaf26Length (i := 44) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 876 := by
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

end Chunk1137

namespace Chunk1138

def targetRow : Rows := [1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 877⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 877⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 877⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 877⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 877⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 877⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 877⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 680], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 877⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 712], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 877⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 792], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 877⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 808], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 877⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 840], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 877⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 904], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 877⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 568], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 877⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 600], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 877⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 616], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 877⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[877]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 877) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 877) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 205) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 205) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexLeft modelSplit26_28Length (i := 45) (by decide)]
  unfold modelSplit26_28
  rw [modelIndexRight modelLeaf26Length (i := 45) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 877 := by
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

end Chunk1138

namespace Chunk1139

def targetRow : Rows := [1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 664], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 877⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 680], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 877⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 712], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 877⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 792], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 877⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 808], ⟨#v[1, 0, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 877⟩, #v[1, 0, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 840], ⟨#v[1, 0, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 877⟩, #v[1, 0, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 904], ⟨#v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 877⟩, #v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[877]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 877) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 877) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 205) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 205) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexLeft modelSplit26_28Length (i := 45) (by decide)]
  unfold modelSplit26_28
  rw [modelIndexRight modelLeaf26Length (i := 45) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 877 := by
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

end Chunk1139

namespace Chunk1140

def targetRow : Rows := [1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 878⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 878⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 878⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 878⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 878⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 878⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 792], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 878⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 568], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 878⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 600], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 878⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 664], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 878⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 792], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 878⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[878]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 878) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 878) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 206) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 206) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexLeft modelSplit26_28Length (i := 46) (by decide)]
  unfold modelSplit26_28
  rw [modelIndexRight modelLeaf26Length (i := 46) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 878 := by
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

end Chunk1140

namespace Chunk1141

def targetRow : Rows := [1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 879⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 879⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 568], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 879⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[879]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 879) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 879) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 207) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 207) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexLeft modelSplit26_28Length (i := 47) (by decide)]
  unfold modelSplit26_28
  rw [modelIndexRight modelLeaf26Length (i := 47) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 879 := by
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

end Chunk1141

namespace Chunk1142

def targetRow : Rows := [1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 880⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 880⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 256], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 880⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 624], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 880⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 688], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 880⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 720], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 880⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 736], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 880⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 816], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 880⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 848], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 880⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 864], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 880⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 912], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 880⟩, #v[0, 1, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 928], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 880⟩, #v[0, 1, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 960], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 880⟩, #v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 624], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 880⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 688], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 880⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 720], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 880⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[880]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 880) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 880) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 208) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 208) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexLeft modelSplit26_28Length (i := 48) (by decide)]
  unfold modelSplit26_28
  rw [modelIndexRight modelLeaf26Length (i := 48) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 880 := by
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

end Chunk1142

namespace Chunk1143

def targetRow : Rows := [1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 736], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 880⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 816], ⟨#v[1, 0, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 880⟩, #v[1, 0, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 848], ⟨#v[1, 0, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 880⟩, #v[1, 0, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 864], ⟨#v[1, 0, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 880⟩, #v[1, 0, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 912], ⟨#v[1, 0, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 880⟩, #v[1, 0, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 928], ⟨#v[1, 0, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 880⟩, #v[1, 0, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 8, 960], ⟨#v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 880⟩, #v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[880]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 880) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 880) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 208) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 208) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexLeft modelSplit26_28Length (i := 48) (by decide)]
  unfold modelSplit26_28
  rw [modelIndexRight modelLeaf26Length (i := 48) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 880 := by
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

end Chunk1143

namespace Chunk1144

def targetRow : Rows := [1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 72]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 72], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 881⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 80], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 881⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 96], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 881⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 136], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 881⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 144], ⟨#v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]⟩, 881⟩, #v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 160], ⟨#v[0, 1, 2, 4, 5, 3, 7, 6, 8, 9, 10, 11]⟩, 881⟩, #v[0, 1, 2, 5, 3, 4, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 264], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 881⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 272], ⟨#v[0, 1, 2, 4, 3, 5, 7, 8, 6, 9, 10, 11]⟩, 881⟩, #v[0, 1, 2, 4, 3, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 288], ⟨#v[0, 1, 2, 4, 5, 3, 7, 8, 6, 9, 10, 11]⟩, 881⟩, #v[0, 1, 2, 5, 3, 4, 8, 6, 7, 9, 10, 11]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 881⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 624], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 881⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 680], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 881⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 688], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 881⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 712], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 881⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 720], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 881⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 808], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 881⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[881]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 881) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 881) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 209) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 209) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexLeft modelSplit26_28Length (i := 49) (by decide)]
  unfold modelSplit26_28
  rw [modelIndexRight modelLeaf26Length (i := 49) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 881 := by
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

end Chunk1144

namespace Chunk1145

def targetRow : Rows := [1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 72]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 816], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 881⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 840], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 881⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 848], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 881⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 904], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 881⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 912], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 881⟩, #v[0, 1, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 616], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 881⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 624], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 881⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 680], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 881⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 688], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 881⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 712], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 881⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 720], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 881⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 808], ⟨#v[1, 0, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 881⟩, #v[1, 0, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 816], ⟨#v[1, 0, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 881⟩, #v[1, 0, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 840], ⟨#v[1, 0, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 881⟩, #v[1, 0, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 848], ⟨#v[1, 0, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 881⟩, #v[1, 0, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 904], ⟨#v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 881⟩, #v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[881]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 881) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 881) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 209) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 209) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexLeft modelSplit26_28Length (i := 49) (by decide)]
  unfold modelSplit26_28
  rw [modelIndexRight modelLeaf26Length (i := 49) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 881 := by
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

end Chunk1145

namespace Chunk1146

def targetRow : Rows := [1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 72]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 912], ⟨#v[1, 0, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 881⟩, #v[1, 0, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[881]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 881) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 881) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 209) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 209) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexLeft modelSplit26_28Length (i := 49) (by decide)]
  unfold modelSplit26_28
  rw [modelIndexRight modelLeaf26Length (i := 49) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 881 := by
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

end Chunk1146

namespace Chunk1147

def targetRow : Rows := [1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 88]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 88], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 882⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 104], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 882⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 112], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 882⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 152], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 882⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 168], ⟨#v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 882⟩, #v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 176], ⟨#v[0, 1, 2, 5, 3, 4, 7, 6, 8, 9, 10, 11]⟩, 882⟩, #v[0, 1, 2, 4, 5, 3, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 280], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 882⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 296], ⟨#v[0, 1, 2, 3, 5, 4, 7, 8, 6, 9, 10, 11]⟩, 882⟩, #v[0, 1, 2, 3, 5, 4, 8, 6, 7, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 304], ⟨#v[0, 1, 2, 5, 3, 4, 7, 8, 6, 9, 10, 11]⟩, 882⟩, #v[0, 1, 2, 4, 5, 3, 8, 6, 7, 9, 10, 11]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 882⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 882⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 624], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 882⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 882⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 680], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 882⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 688], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 882⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 792], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 882⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[882]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 882) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 882) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 210) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 210) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexLeft modelSplit26_28Length (i := 50) (by decide)]
  unfold modelSplit26_28
  rw [modelIndexRight modelLeaf26Length (i := 50) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 882 := by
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

end Chunk1147

namespace Chunk1148

def targetRow : Rows := [1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 88]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 808], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 882⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 816], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 882⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 600], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 882⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 616], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 882⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 624], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 882⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 664], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 882⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 680], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 882⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 688], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 882⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 792], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 882⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 808], ⟨#v[1, 0, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 882⟩, #v[1, 0, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 816], ⟨#v[1, 0, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 882⟩, #v[1, 0, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[882]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 882) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 882) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 210) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 210) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexLeft modelSplit26_28Length (i := 50) (by decide)]
  unfold modelSplit26_28
  rw [modelIndexRight modelLeaf26Length (i := 50) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 882 := by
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

end Chunk1148

namespace Chunk1149

def targetRow : Rows := [1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 883⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 883⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 312], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 883⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 883⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 883⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 883⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 624], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 883⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 568], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 883⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 600], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 883⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 616], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 883⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 120, 624], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 883⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[883]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 883) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 883) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 211) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 211) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexLeft modelSplit26_28Length (i := 51) (by decide)]
  unfold modelSplit26_28
  rw [modelIndexRight modelLeaf26Length (i := 51) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 883 := by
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

end Chunk1149

namespace Chunk1150

def targetRow : Rows := [1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 192]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 192], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 884⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 320], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 884⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 384], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 884⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 736], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 884⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 864], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 884⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 928], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 884⟩, #v[0, 1, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 960], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 884⟩, #v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 736], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 884⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 864], ⟨#v[1, 0, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 884⟩, #v[1, 0, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 928], ⟨#v[1, 0, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 884⟩, #v[1, 0, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[3064, 1016, 1528, 0, 0, 0, 0, 0, 0, 0, 24, 960], ⟨#v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 884⟩, #v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[884]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 884) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 884) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 212) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 212) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexLeft modelSplit26_28Length (i := 52) (by decide)]
  unfold modelSplit26_28
  rw [modelIndexRight modelLeaf26Length (i := 52) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 884 := by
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

end Chunk1150

namespace Chunk1151

def targetRow : Rows := [1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 200]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 200], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 885⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 208], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 885⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 224], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 885⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 328], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 885⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 336], ⟨#v[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 11]⟩, 885⟩, #v[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 352], ⟨#v[0, 1, 2, 4, 5, 3, 6, 8, 7, 9, 10, 11]⟩, 885⟩, #v[0, 1, 2, 5, 3, 4, 6, 8, 7, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 392], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 885⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 400], ⟨#v[0, 1, 2, 4, 3, 5, 8, 6, 7, 9, 10, 11]⟩, 885⟩, #v[0, 1, 2, 4, 3, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 568, 416], ⟨#v[0, 1, 2, 4, 5, 3, 8, 6, 7, 9, 10, 11]⟩, 885⟩, #v[0, 1, 2, 5, 3, 4, 7, 8, 6, 9, 10, 11]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 712], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 885⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 720], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 885⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 736], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 885⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 840], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 885⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 848], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 885⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 864], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 885⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[1016, 3064, 1528, 0, 0, 0, 0, 0, 0, 0, 56, 904], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 885⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[885]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 885) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexRight modelSplit00_21Length (i := 885) (by decide)]
  unfold modelSplit21_42
  rw [modelIndexLeft modelSplit21_31Length (i := 213) (by decide)]
  unfold modelSplit21_31
  rw [modelIndexRight modelSplit21_26Length (i := 213) (by decide)]
  unfold modelSplit26_31
  rw [modelIndexLeft modelSplit26_28Length (i := 53) (by decide)]
  unfold modelSplit26_28
  rw [modelIndexRight modelLeaf26Length (i := 53) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 885 := by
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

end Chunk1151

#print axioms Chunk1128.target_located
#print axioms Chunk1128.route_verified
#print axioms Chunk1129.target_located
#print axioms Chunk1129.route_verified
#print axioms Chunk1130.target_located
#print axioms Chunk1130.route_verified
#print axioms Chunk1131.target_located
#print axioms Chunk1131.route_verified
#print axioms Chunk1132.target_located
#print axioms Chunk1132.route_verified
#print axioms Chunk1133.target_located
#print axioms Chunk1133.route_verified
#print axioms Chunk1134.target_located
#print axioms Chunk1134.route_verified
#print axioms Chunk1135.target_located
#print axioms Chunk1135.route_verified
#print axioms Chunk1136.target_located
#print axioms Chunk1136.route_verified
#print axioms Chunk1137.target_located
#print axioms Chunk1137.route_verified
#print axioms Chunk1138.target_located
#print axioms Chunk1138.route_verified
#print axioms Chunk1139.target_located
#print axioms Chunk1139.route_verified
#print axioms Chunk1140.target_located
#print axioms Chunk1140.route_verified
#print axioms Chunk1141.target_located
#print axioms Chunk1141.route_verified
#print axioms Chunk1142.target_located
#print axioms Chunk1142.route_verified
#print axioms Chunk1143.target_located
#print axioms Chunk1143.route_verified
#print axioms Chunk1144.target_located
#print axioms Chunk1144.route_verified
#print axioms Chunk1145.target_located
#print axioms Chunk1145.route_verified
#print axioms Chunk1146.target_located
#print axioms Chunk1146.route_verified
#print axioms Chunk1147.target_located
#print axioms Chunk1147.route_verified
#print axioms Chunk1148.target_located
#print axioms Chunk1148.route_verified
#print axioms Chunk1149.target_located
#print axioms Chunk1149.route_verified
#print axioms Chunk1150.target_located
#print axioms Chunk1150.route_verified
#print axioms Chunk1151.target_located
#print axioms Chunk1151.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
