module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0744

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 508]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 792], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 585⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 808], ⟨#v[1, 0, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 585⟩, #v[1, 0, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 816], ⟨#v[1, 0, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 585⟩, #v[1, 0, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 840], ⟨#v[1, 0, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 585⟩, #v[1, 0, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 848], ⟨#v[1, 0, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 585⟩, #v[1, 0, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 864], ⟨#v[1, 0, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 585⟩, #v[1, 0, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 904], ⟨#v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 585⟩, #v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 912], ⟨#v[1, 0, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 585⟩, #v[1, 0, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 928], ⟨#v[1, 0, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 585⟩, #v[1, 0, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 960], ⟨#v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 585⟩, #v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[585]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 585) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 585) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 585) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 265) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 105) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 585 := by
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

end Chunk0744

namespace Chunk0745

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 586⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 586⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 586⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 586⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 624], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 586⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 586⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 680], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 586⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 688], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 586⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 712], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 586⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 720], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 586⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 736], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 586⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 792], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 586⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 808], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 586⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 816], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 586⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 840], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 586⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 848], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 586⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[586]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 586) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 586) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 586) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 266) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 106) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 586 := by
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

end Chunk0745

namespace Chunk0746

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 864], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 586⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 904], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 586⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 912], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 586⟩, #v[0, 1, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 928], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 586⟩, #v[0, 1, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 960], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 586⟩, #v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 568], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 586⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 600], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 586⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 616], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 586⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 624], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 586⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 664], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 586⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 680], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 586⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 688], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 586⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 712], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 586⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 720], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 586⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 736], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 586⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 792], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 586⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[586]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 586) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 586) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 586) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 266) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 106) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 586 := by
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

end Chunk0746

namespace Chunk0747

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 808], ⟨#v[1, 0, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 586⟩, #v[1, 0, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 816], ⟨#v[1, 0, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 586⟩, #v[1, 0, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 840], ⟨#v[1, 0, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 586⟩, #v[1, 0, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 848], ⟨#v[1, 0, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 586⟩, #v[1, 0, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 864], ⟨#v[1, 0, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 586⟩, #v[1, 0, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 904], ⟨#v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 586⟩, #v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 912], ⟨#v[1, 0, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 586⟩, #v[1, 0, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 928], ⟨#v[1, 0, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 586⟩, #v[1, 0, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 960], ⟨#v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 586⟩, #v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[586]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 586) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 586) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 586) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 266) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 106) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 586 := by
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

end Chunk0747

namespace Chunk0748

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 587⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 587⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 587⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 587⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 624], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 587⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 587⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 680], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 587⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 688], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 587⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 712], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 587⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 720], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 587⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 736], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 587⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 792], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 587⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 808], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 587⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 816], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 587⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 840], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 587⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 848], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 587⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[587]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 587) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 587) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 587) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 267) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 107) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 587 := by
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

end Chunk0748

namespace Chunk0749

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 864], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 587⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 904], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 587⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 912], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 587⟩, #v[0, 1, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 928], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 587⟩, #v[0, 1, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 960], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 587⟩, #v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 1016], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 587⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[587]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 587) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 587) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 587) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 267) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 107) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 587 := by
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

end Chunk0749

namespace Chunk0750

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 1592]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 1592], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 588⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[588]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 588) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 588) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 588) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 268) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 108) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 588 := by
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

end Chunk0750

namespace Chunk0751

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 2042]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 2042], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 589⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 568, 2040], ⟨#v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]⟩, 589⟩, #v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 568], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 589⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 600], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 589⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 616], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 589⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 624], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 589⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 664], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 589⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 680], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 589⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 688], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 589⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 712], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 589⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 720], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 589⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 736], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 589⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 792], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 589⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 808], ⟨#v[1, 0, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 589⟩, #v[1, 0, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 816], ⟨#v[1, 0, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 589⟩, #v[1, 0, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 840], ⟨#v[1, 0, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 589⟩, #v[1, 0, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[589]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 589) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 589) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 589) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 269) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 109) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 589 := by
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

end Chunk0751

namespace Chunk0752

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 2042]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 848], ⟨#v[1, 0, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 589⟩, #v[1, 0, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 864], ⟨#v[1, 0, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 589⟩, #v[1, 0, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 904], ⟨#v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 589⟩, #v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 912], ⟨#v[1, 0, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 589⟩, #v[1, 0, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 928], ⟨#v[1, 0, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 589⟩, #v[1, 0, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 960], ⟨#v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 589⟩, #v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[589]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 589) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 589) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 589) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 269) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 109) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 589 := by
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

end Chunk0752

namespace Chunk0753

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 590⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 590⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 590⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 590⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 590⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 590⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 728], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 590⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 744], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 590⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 824], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]⟩, 590⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 856], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 11, 10]⟩, 590⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 872], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 11, 10]⟩, 590⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 920], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]⟩, 590⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 936], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 11, 10]⟩, 590⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 968], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]⟩, 590⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 632], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 590⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 696], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 590⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[590]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 590) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 590) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 590) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 270) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 110) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 590 := by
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

end Chunk0753

namespace Chunk0754

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 728], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 590⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 744], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 590⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 824], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]⟩, 590⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 856], ⟨#v[1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 11, 10]⟩, 590⟩, #v[1, 0, 2, 3, 4, 6, 8, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 872], ⟨#v[1, 0, 2, 3, 7, 4, 5, 8, 6, 9, 11, 10]⟩, 590⟩, #v[1, 0, 2, 3, 5, 6, 8, 4, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 920], ⟨#v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]⟩, 590⟩, #v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 936], ⟨#v[1, 0, 2, 3, 7, 4, 8, 5, 6, 9, 11, 10]⟩, 590⟩, #v[1, 0, 2, 3, 5, 7, 8, 4, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 968], ⟨#v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]⟩, 590⟩, #v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[590]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 590) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 590) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 590) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 270) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 110) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 590 := by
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

end Chunk0754

namespace Chunk0755

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 591⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 591⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 752], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 591⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 880], ⟨#v[0, 1, 2, 7, 3, 4, 5, 8, 6, 9, 11, 10]⟩, 591⟩, #v[0, 1, 2, 4, 5, 6, 8, 3, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 944], ⟨#v[0, 1, 2, 7, 3, 4, 8, 5, 6, 9, 11, 10]⟩, 591⟩, #v[0, 1, 2, 4, 5, 7, 8, 3, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 976], ⟨#v[0, 1, 2, 7, 3, 8, 4, 5, 6, 9, 11, 10]⟩, 591⟩, #v[0, 1, 2, 4, 6, 7, 8, 3, 5, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 992], ⟨#v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]⟩, 591⟩, #v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 752], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 591⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 880], ⟨#v[1, 0, 2, 7, 3, 4, 5, 8, 6, 9, 11, 10]⟩, 591⟩, #v[1, 0, 2, 4, 5, 6, 8, 3, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 944], ⟨#v[1, 0, 2, 7, 3, 4, 8, 5, 6, 9, 11, 10]⟩, 591⟩, #v[1, 0, 2, 4, 5, 7, 8, 3, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 976], ⟨#v[1, 0, 2, 7, 3, 8, 4, 5, 6, 9, 11, 10]⟩, 591⟩, #v[1, 0, 2, 4, 6, 7, 8, 3, 5, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 992], ⟨#v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]⟩, 591⟩, #v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[591]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 591) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 591) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 591) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 271) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 111) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 591 := by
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

end Chunk0755

namespace Chunk0756

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 508]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 508], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 592⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 632, 504], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 592⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 592⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 592⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 728], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 592⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 744], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 592⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 752], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 592⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 824], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]⟩, 592⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 856], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 11, 10]⟩, 592⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 872], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 11, 10]⟩, 592⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 880], ⟨#v[0, 1, 2, 7, 3, 4, 5, 8, 6, 9, 11, 10]⟩, 592⟩, #v[0, 1, 2, 4, 5, 6, 8, 3, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 920], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]⟩, 592⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 936], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 11, 10]⟩, 592⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 944], ⟨#v[0, 1, 2, 7, 3, 4, 8, 5, 6, 9, 11, 10]⟩, 592⟩, #v[0, 1, 2, 4, 5, 7, 8, 3, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 968], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]⟩, 592⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 976], ⟨#v[0, 1, 2, 7, 3, 8, 4, 5, 6, 9, 11, 10]⟩, 592⟩, #v[0, 1, 2, 4, 6, 7, 8, 3, 5, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[592]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 592) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 592) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 592) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 272) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 112) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 592 := by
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

end Chunk0756

namespace Chunk0757

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 508]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 992], ⟨#v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]⟩, 592⟩, #v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 632], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 592⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 696], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 592⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 728], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 592⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 744], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 592⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 752], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 592⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 824], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]⟩, 592⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 856], ⟨#v[1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 11, 10]⟩, 592⟩, #v[1, 0, 2, 3, 4, 6, 8, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 872], ⟨#v[1, 0, 2, 3, 7, 4, 5, 8, 6, 9, 11, 10]⟩, 592⟩, #v[1, 0, 2, 3, 5, 6, 8, 4, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 880], ⟨#v[1, 0, 2, 7, 3, 4, 5, 8, 6, 9, 11, 10]⟩, 592⟩, #v[1, 0, 2, 4, 5, 6, 8, 3, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 920], ⟨#v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]⟩, 592⟩, #v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 936], ⟨#v[1, 0, 2, 3, 7, 4, 8, 5, 6, 9, 11, 10]⟩, 592⟩, #v[1, 0, 2, 3, 5, 7, 8, 4, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 944], ⟨#v[1, 0, 2, 7, 3, 4, 8, 5, 6, 9, 11, 10]⟩, 592⟩, #v[1, 0, 2, 4, 5, 7, 8, 3, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 968], ⟨#v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]⟩, 592⟩, #v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 976], ⟨#v[1, 0, 2, 7, 3, 8, 4, 5, 6, 9, 11, 10]⟩, 592⟩, #v[1, 0, 2, 4, 6, 7, 8, 3, 5, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 992], ⟨#v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]⟩, 592⟩, #v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[592]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 592) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 592) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 592) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 272) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 112) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 592 := by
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

end Chunk0757

namespace Chunk0758

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 593⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 593⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 593⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 728], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 593⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 744], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 593⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 752], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 593⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 824], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]⟩, 593⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 856], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 11, 10]⟩, 593⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 872], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 11, 10]⟩, 593⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 880], ⟨#v[0, 1, 2, 7, 3, 4, 5, 8, 6, 9, 11, 10]⟩, 593⟩, #v[0, 1, 2, 4, 5, 6, 8, 3, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 920], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]⟩, 593⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 936], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 11, 10]⟩, 593⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 944], ⟨#v[0, 1, 2, 7, 3, 4, 8, 5, 6, 9, 11, 10]⟩, 593⟩, #v[0, 1, 2, 4, 5, 7, 8, 3, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 968], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]⟩, 593⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 976], ⟨#v[0, 1, 2, 7, 3, 8, 4, 5, 6, 9, 11, 10]⟩, 593⟩, #v[0, 1, 2, 4, 6, 7, 8, 3, 5, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 512, 992], ⟨#v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]⟩, 593⟩, #v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[593]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 593) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 593) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 593) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 273) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 113) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 593 := by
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

end Chunk0758

namespace Chunk0759

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 632], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 593⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 696], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 593⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 728], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 593⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 744], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 593⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 752], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 593⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 824], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]⟩, 593⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 856], ⟨#v[1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 11, 10]⟩, 593⟩, #v[1, 0, 2, 3, 4, 6, 8, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 872], ⟨#v[1, 0, 2, 3, 7, 4, 5, 8, 6, 9, 11, 10]⟩, 593⟩, #v[1, 0, 2, 3, 5, 6, 8, 4, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 880], ⟨#v[1, 0, 2, 7, 3, 4, 5, 8, 6, 9, 11, 10]⟩, 593⟩, #v[1, 0, 2, 4, 5, 6, 8, 3, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 920], ⟨#v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]⟩, 593⟩, #v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 936], ⟨#v[1, 0, 2, 3, 7, 4, 8, 5, 6, 9, 11, 10]⟩, 593⟩, #v[1, 0, 2, 3, 5, 7, 8, 4, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 944], ⟨#v[1, 0, 2, 7, 3, 4, 8, 5, 6, 9, 11, 10]⟩, 593⟩, #v[1, 0, 2, 4, 5, 7, 8, 3, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 968], ⟨#v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]⟩, 593⟩, #v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 976], ⟨#v[1, 0, 2, 7, 3, 8, 4, 5, 6, 9, 11, 10]⟩, 593⟩, #v[1, 0, 2, 4, 6, 7, 8, 3, 5, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 512, 992], ⟨#v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]⟩, 593⟩, #v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[593]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 593) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 593) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 593) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 273) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 113) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 593 := by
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

end Chunk0759

namespace Chunk0760

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 1017], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 594⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 594⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 594⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 728], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 594⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 744], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 594⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 752], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 594⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 824], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]⟩, 594⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 856], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 11, 10]⟩, 594⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 872], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 11, 10]⟩, 594⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 880], ⟨#v[0, 1, 2, 7, 3, 4, 5, 8, 6, 9, 11, 10]⟩, 594⟩, #v[0, 1, 2, 4, 5, 6, 8, 3, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 920], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]⟩, 594⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 936], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 11, 10]⟩, 594⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 944], ⟨#v[0, 1, 2, 7, 3, 4, 8, 5, 6, 9, 11, 10]⟩, 594⟩, #v[0, 1, 2, 4, 5, 7, 8, 3, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 968], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]⟩, 594⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 976], ⟨#v[0, 1, 2, 7, 3, 8, 4, 5, 6, 9, 11, 10]⟩, 594⟩, #v[0, 1, 2, 4, 6, 7, 8, 3, 5, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 1017, 992], ⟨#v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]⟩, 594⟩, #v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[594]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 594) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 594) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 594) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 274) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 114) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 594 := by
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

end Chunk0760

namespace Chunk0761

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 1017]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 1016], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 594⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[594]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 594) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 594) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 594) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 274) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 114) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 594 := by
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

end Chunk0761

namespace Chunk0762

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 1656]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 1656], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 595⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[595]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 595) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 595) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 595) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 275) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 115) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 595 := by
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

end Chunk0762

namespace Chunk0763

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 2042]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 2042], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 596⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 632, 2040], ⟨#v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]⟩, 596⟩, #v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 632], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 596⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 696], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 596⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 728], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 596⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 744], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 596⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 752], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 596⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 824], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]⟩, 596⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 856], ⟨#v[1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 11, 10]⟩, 596⟩, #v[1, 0, 2, 3, 4, 6, 8, 5, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 872], ⟨#v[1, 0, 2, 3, 7, 4, 5, 8, 6, 9, 11, 10]⟩, 596⟩, #v[1, 0, 2, 3, 5, 6, 8, 4, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 880], ⟨#v[1, 0, 2, 7, 3, 4, 5, 8, 6, 9, 11, 10]⟩, 596⟩, #v[1, 0, 2, 4, 5, 6, 8, 3, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 920], ⟨#v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]⟩, 596⟩, #v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 936], ⟨#v[1, 0, 2, 3, 7, 4, 8, 5, 6, 9, 11, 10]⟩, 596⟩, #v[1, 0, 2, 3, 5, 7, 8, 4, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 944], ⟨#v[1, 0, 2, 7, 3, 4, 8, 5, 6, 9, 11, 10]⟩, 596⟩, #v[1, 0, 2, 4, 5, 7, 8, 3, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 968], ⟨#v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]⟩, 596⟩, #v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 976], ⟨#v[1, 0, 2, 7, 3, 8, 4, 5, 6, 9, 11, 10]⟩, 596⟩, #v[1, 0, 2, 4, 6, 7, 8, 3, 5, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[596]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 596) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 596) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 596) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 276) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 116) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 596 := by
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

end Chunk0763

namespace Chunk0764

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 2042]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 3065, 992], ⟨#v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]⟩, 596⟩, #v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[596]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 596) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 596) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 596) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 276) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 116) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 596 := by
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

end Chunk0764

namespace Chunk0765

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 597⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 597⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 597⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 597⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 597⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 597⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]⟩, 597⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 952], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]⟩, 597⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 984], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]⟩, 597⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1000], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]⟩, 597⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 760], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 597⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 888], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]⟩, 597⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 952], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]⟩, 597⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 984], ⟨#v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]⟩, 597⟩, #v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1000], ⟨#v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]⟩, 597⟩, #v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[597]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 597) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 597) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 597) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 277) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 117) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 597 := by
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

end Chunk0765

namespace Chunk0766

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 598⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1008], ⟨#v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]⟩, 598⟩, #v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1008], ⟨#v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]⟩, 598⟩, #v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[598]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 598) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 598) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 598) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 278) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 118) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 598 := by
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

end Chunk0766

namespace Chunk0767

def targetRow : Rows := [1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 508]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 508], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 599⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 2040, 2552, 0, 0, 0, 0, 0, 0, 0, 760, 504], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 599⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 599⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]⟩, 599⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 952], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]⟩, 599⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 984], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]⟩, 599⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 1000], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]⟩, 599⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]), (⟨[1016, 3064, 504, 0, 0, 0, 0, 0, 0, 0, 508, 1008], ⟨#v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]⟩, 599⟩, #v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 760], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 599⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 888], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]⟩, 599⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 952], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]⟩, 599⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 984], ⟨#v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]⟩, 599⟩, #v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 1000], ⟨#v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]⟩, 599⟩, #v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]), (⟨[3064, 1016, 504, 0, 0, 0, 0, 0, 0, 0, 508, 1008], ⟨#v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]⟩, 599⟩, #v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[599]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexLeft modelSplit00_42Length (i := 599) (by decide)]
  unfold modelSplit00_42
  rw [modelIndexLeft modelSplit00_21Length (i := 599) (by decide)]
  unfold modelSplit00_21
  rw [modelIndexRight modelSplit00_10Length (i := 599) (by decide)]
  unfold modelSplit10_21
  rw [modelIndexRight modelSplit10_15Length (i := 279) (by decide)]
  unfold modelSplit15_21
  rw [modelIndexRight modelSplit15_18Length (i := 119) (by decide)]
  unfold modelSplit18_21
  rw [modelIndexLeft modelLeaf18Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 599 := by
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

end Chunk0767

#print axioms Chunk0744.target_located
#print axioms Chunk0744.route_verified
#print axioms Chunk0745.target_located
#print axioms Chunk0745.route_verified
#print axioms Chunk0746.target_located
#print axioms Chunk0746.route_verified
#print axioms Chunk0747.target_located
#print axioms Chunk0747.route_verified
#print axioms Chunk0748.target_located
#print axioms Chunk0748.route_verified
#print axioms Chunk0749.target_located
#print axioms Chunk0749.route_verified
#print axioms Chunk0750.target_located
#print axioms Chunk0750.route_verified
#print axioms Chunk0751.target_located
#print axioms Chunk0751.route_verified
#print axioms Chunk0752.target_located
#print axioms Chunk0752.route_verified
#print axioms Chunk0753.target_located
#print axioms Chunk0753.route_verified
#print axioms Chunk0754.target_located
#print axioms Chunk0754.route_verified
#print axioms Chunk0755.target_located
#print axioms Chunk0755.route_verified
#print axioms Chunk0756.target_located
#print axioms Chunk0756.route_verified
#print axioms Chunk0757.target_located
#print axioms Chunk0757.route_verified
#print axioms Chunk0758.target_located
#print axioms Chunk0758.route_verified
#print axioms Chunk0759.target_located
#print axioms Chunk0759.route_verified
#print axioms Chunk0760.target_located
#print axioms Chunk0760.route_verified
#print axioms Chunk0761.target_located
#print axioms Chunk0761.route_verified
#print axioms Chunk0762.target_located
#print axioms Chunk0762.route_verified
#print axioms Chunk0763.target_located
#print axioms Chunk0763.route_verified
#print axioms Chunk0764.target_located
#print axioms Chunk0764.route_verified
#print axioms Chunk0765.target_located
#print axioms Chunk0765.route_verified
#print axioms Chunk0766.target_located
#print axioms Chunk0766.route_verified
#print axioms Chunk0767.target_located
#print axioms Chunk0767.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
