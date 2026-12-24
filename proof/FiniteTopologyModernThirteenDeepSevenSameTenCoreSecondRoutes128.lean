module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk3072

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2513⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2513]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2513) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1169) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 497) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 177) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 17) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2513 := by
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

end Chunk3072

namespace Chunk3073

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 520]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2514⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2514⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 2514⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 2514⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 640], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 2514⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 768], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]⟩, 2514⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2514⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2514]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2514) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1170) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 498) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 178) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 18) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2514 := by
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

end Chunk3073

namespace Chunk3074

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 536]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2515⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2515⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 560], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 2515⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2515⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 592], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 2515⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 608], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 2515⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2515⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 656], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 2515⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 672], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 2515⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 704], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 2515⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 776], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 2515⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 784], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 10, 11]⟩, 2515⟩, #v[0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 800], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 10, 11]⟩, 2515⟩, #v[0, 1, 2, 5, 8, 3, 4, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 832], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 10, 11]⟩, 2515⟩, #v[0, 1, 2, 6, 8, 3, 4, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 896], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 10, 11]⟩, 2515⟩, #v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2515⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2515]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2515) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1171) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 499) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 179) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 19) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2515 := by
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

end Chunk3074

namespace Chunk3075

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 568]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 624], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 680], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 688], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 712], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 720], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 736], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 792], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 808], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 816], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 840], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 848], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 864], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2516]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2516) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1172) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 500) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 180) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 20) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2516 := by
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

end Chunk3075

namespace Chunk3076

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 568]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 904], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 912], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 4, 7, 8, 3, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 928], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 5, 7, 8, 3, 4, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 960], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2516⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2516]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2516) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1172) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 500) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 180) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 20) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2516 := by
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

end Chunk3076

namespace Chunk3077

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 632]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2517⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2517⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 728], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2517⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 744], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2517⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 752], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 2517⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 824], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2517⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 856], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 2517⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 872], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 2517⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 880], ⟨#v[0, 1, 2, 7, 3, 4, 5, 8, 6, 9, 10, 11]⟩, 2517⟩, #v[0, 1, 2, 4, 5, 6, 8, 3, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 920], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 2517⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 936], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 2517⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 944], ⟨#v[0, 1, 2, 7, 3, 4, 8, 5, 6, 9, 10, 11]⟩, 2517⟩, #v[0, 1, 2, 4, 5, 7, 8, 3, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 968], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 2517⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 976], ⟨#v[0, 1, 2, 7, 3, 8, 4, 5, 6, 9, 10, 11]⟩, 2517⟩, #v[0, 1, 2, 4, 6, 7, 8, 3, 5, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 992], ⟨#v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 10, 11]⟩, 2517⟩, #v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2517⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2517]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2517) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1173) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 501) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 181) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 21) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2517 := by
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

end Chunk3077

namespace Chunk3078

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 760]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2518⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2518⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 952], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2518⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 984], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2518⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 1000], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 2518⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 1008], ⟨#v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11]⟩, 2518⟩, #v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2518⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2518]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2518) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1174) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 502) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 182) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 22) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2518 := by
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

end Chunk3078

namespace Chunk3079

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 520]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2519⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2519]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2519) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1175) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 503) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 183) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 23) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2519 := by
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

end Chunk3079

namespace Chunk3080

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 528]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 528], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2520⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 544], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2520⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 576], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2520⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 640], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2520⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 768], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 2520⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2520]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2520) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1176) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 504) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 184) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 24) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2520 := by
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

end Chunk3080

namespace Chunk3081

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 536]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2521⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2521⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2521⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2521⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 776], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 2521⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2521⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 528], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2521⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2521]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2521) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1177) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 505) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 185) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 25) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2521 := by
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

end Chunk3081

namespace Chunk3082

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 560]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 560], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2522⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 592], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2522⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 608], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2522⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 656], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2522⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 672], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 2522⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 704], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 2522⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 784], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2522⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 800], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 2522⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 832], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 2522⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 896], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 2522⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 544], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2522⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 576], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2522⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 640], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2522⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 768], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2522⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2522]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2522) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1178) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 506) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 186) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 26) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2522 := by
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

end Chunk3082

namespace Chunk3083

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 568]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2523⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2523⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2523⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2523⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 680], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 2523⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 712], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 2523⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 792], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2523⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 808], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 2523⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 840], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 2523⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 904], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 2523⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2523⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 528], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2523⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 544], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2523⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2523]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2523) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1179) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 507) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 187) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 27) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2523 := by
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

end Chunk3083

namespace Chunk3084

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 624]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 624], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2524⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 688], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2524⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 720], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2524⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 736], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2524⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 816], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2524⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 848], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 2524⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 864], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 2524⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 912], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 2524⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 928], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 2524⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 960], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 2524⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 576], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2524⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 640], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2524⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 768], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2524⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2524]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2524) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1180) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 508) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 188) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 28) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2524 := by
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

end Chunk3084

namespace Chunk3085

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 632]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2525⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2525⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 728], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2525⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 744], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2525⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 824], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2525⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 856], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 2525⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 872], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 2525⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 920], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 2525⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 936], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 2525⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 968], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 2525⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2525⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 528], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2525⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 544], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2525⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 576], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2525⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2525]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2525) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1181) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 509) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 189) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 29) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2525 := by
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

end Chunk3085

namespace Chunk3086

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 752]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 752], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2526⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 880], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2526⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 944], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2526⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 976], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2526⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 992], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 2526⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 640], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2526⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 768], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2526⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2526]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2526) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1182) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 510) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 190) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 30) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2526 := by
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

end Chunk3086

namespace Chunk3087

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 760]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2527⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2527⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 952], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2527⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 984], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2527⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 1000], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 2527⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2527⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 528], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2527⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 544], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2527⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 576], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2527⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 640], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2527⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2527]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2527) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1183) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 511) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 191) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 31) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2527 := by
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

end Chunk3087

namespace Chunk3088

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 1008]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 520, 1008], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2528⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 768], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩, 2528⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2528]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2528) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1184) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 512) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 192) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 32) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 32) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2528 := by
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

end Chunk3088

namespace Chunk3089

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 536]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2529⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2529]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2529) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1185) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 513) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 193) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 33) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 33) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2529 := by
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

end Chunk3089

namespace Chunk3090

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 552]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 552], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2530⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 560], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2530⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 584], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2530⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 592], ⟨#v[0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11]⟩, 2530⟩, #v[0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 648], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2530⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 656], ⟨#v[0, 1, 2, 4, 3, 6, 7, 5, 8, 9, 10, 11]⟩, 2530⟩, #v[0, 1, 2, 4, 3, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 776], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2530⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 784], ⟨#v[0, 1, 2, 4, 3, 6, 7, 8, 5, 9, 10, 11]⟩, 2530⟩, #v[0, 1, 2, 4, 3, 8, 5, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2530]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2530) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1186) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 514) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 194) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 34) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 34) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2530 := by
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

end Chunk3090

namespace Chunk3091

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 568]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2531⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2531⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2531⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 792], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2531⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2531⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 552], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 2531⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 560], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 2531⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2531]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2531) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1187) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 515) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 195) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 35) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 35) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2531 := by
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

end Chunk3091

namespace Chunk3092

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 608]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 608], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2532⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 672], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2532⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 704], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2532⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 800], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2532⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 832], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 2532⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 896], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 2532⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2532]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2532) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1188) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 516) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 196) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 36) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 36) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2532 := by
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

end Chunk3092

namespace Chunk3093

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 616]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 616], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2533⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 624], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2533⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 680], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2533⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 688], ⟨#v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]⟩, 2533⟩, #v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 712], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2533⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 720], ⟨#v[0, 1, 2, 4, 3, 7, 5, 6, 8, 9, 10, 11]⟩, 2533⟩, #v[0, 1, 2, 4, 3, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 808], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2533⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 816], ⟨#v[0, 1, 2, 4, 3, 5, 7, 8, 6, 9, 10, 11]⟩, 2533⟩, #v[0, 1, 2, 4, 3, 5, 8, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 840], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 2533⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 848], ⟨#v[0, 1, 2, 4, 3, 7, 5, 8, 6, 9, 10, 11]⟩, 2533⟩, #v[0, 1, 2, 4, 3, 6, 8, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 904], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 2533⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 912], ⟨#v[0, 1, 2, 4, 3, 7, 8, 5, 6, 9, 10, 11]⟩, 2533⟩, #v[0, 1, 2, 4, 3, 7, 8, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 584], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 2533⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 592], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 2533⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 608], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 2533⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 648], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 2533⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2533]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2533) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1189) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 517) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 197) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 37) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 37) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2533 := by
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

end Chunk3093

namespace Chunk3094

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 616]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 656], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 2533⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 672], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 2533⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 776], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 2533⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 784], ⟨#v[1, 0, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 2533⟩, #v[1, 0, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 800], ⟨#v[1, 0, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 2533⟩, #v[1, 0, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2533]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2533) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1189) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 517) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 197) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 37) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 37) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2533 := by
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

end Chunk3094

namespace Chunk3095

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 632]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2534⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2534⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 728], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2534⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 824], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2534⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 856], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 2534⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 920], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 2534⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2534⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 552], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 2534⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 560], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 2534⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 584], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 2534⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 592], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 2534⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 608], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 2534⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2534]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2534) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1190) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 518) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 198) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 38) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 38) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2534 := by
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

end Chunk3095

#print axioms Chunk3072.target_located
#print axioms Chunk3072.route_verified
#print axioms Chunk3073.target_located
#print axioms Chunk3073.route_verified
#print axioms Chunk3074.target_located
#print axioms Chunk3074.route_verified
#print axioms Chunk3075.target_located
#print axioms Chunk3075.route_verified
#print axioms Chunk3076.target_located
#print axioms Chunk3076.route_verified
#print axioms Chunk3077.target_located
#print axioms Chunk3077.route_verified
#print axioms Chunk3078.target_located
#print axioms Chunk3078.route_verified
#print axioms Chunk3079.target_located
#print axioms Chunk3079.route_verified
#print axioms Chunk3080.target_located
#print axioms Chunk3080.route_verified
#print axioms Chunk3081.target_located
#print axioms Chunk3081.route_verified
#print axioms Chunk3082.target_located
#print axioms Chunk3082.route_verified
#print axioms Chunk3083.target_located
#print axioms Chunk3083.route_verified
#print axioms Chunk3084.target_located
#print axioms Chunk3084.route_verified
#print axioms Chunk3085.target_located
#print axioms Chunk3085.route_verified
#print axioms Chunk3086.target_located
#print axioms Chunk3086.route_verified
#print axioms Chunk3087.target_located
#print axioms Chunk3087.route_verified
#print axioms Chunk3088.target_located
#print axioms Chunk3088.route_verified
#print axioms Chunk3089.target_located
#print axioms Chunk3089.route_verified
#print axioms Chunk3090.target_located
#print axioms Chunk3090.route_verified
#print axioms Chunk3091.target_located
#print axioms Chunk3091.route_verified
#print axioms Chunk3092.target_located
#print axioms Chunk3092.route_verified
#print axioms Chunk3093.target_located
#print axioms Chunk3093.route_verified
#print axioms Chunk3094.target_located
#print axioms Chunk3094.route_verified
#print axioms Chunk3095.target_located
#print axioms Chunk3095.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
