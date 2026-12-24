module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk1992

def targetRow : Rows := [1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1583⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1583⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]⟩, 1583⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 440], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]⟩, 1583⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 472], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]⟩, 1583⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 488], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]⟩, 1583⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 496], ⟨#v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]⟩, 1583⟩, #v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1583]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1583) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 239) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 239) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexRight modelSplit42_47Length (i := 239) (by decide)]
  unfold modelSplit47_52
  rw [modelIndexRight modelSplit47_49Length (i := 79) (by decide)]
  unfold modelSplit49_52
  rw [modelIndexLeft modelLeaf49Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1583 := by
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

end Chunk1992

namespace Chunk1993

def targetRow : Rows := [1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 520]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1584⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1584⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1584⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 1584⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 640], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 1584⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 520, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1584⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 520, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]⟩, 1584⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 520, 440], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]⟩, 1584⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 520, 472], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]⟩, 1584⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 520, 488], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]⟩, 1584⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1584]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1584) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 240) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 240) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexRight modelSplit42_47Length (i := 240) (by decide)]
  unfold modelSplit47_52
  rw [modelIndexRight modelSplit47_49Length (i := 80) (by decide)]
  unfold modelSplit49_52
  rw [modelIndexLeft modelLeaf49Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1584 := by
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

end Chunk1993

namespace Chunk1994

def targetRow : Rows := [1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 536]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1585⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1585⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 560], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1585⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1585⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 592], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 1585⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 608], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 1585⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1585⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 656], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 1585⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 672], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 1585⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 704], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 1585⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 536, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1585⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 536, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]⟩, 1585⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 536, 440], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]⟩, 1585⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 536, 472], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]⟩, 1585⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1585]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1585) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 241) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 241) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexRight modelSplit42_47Length (i := 241) (by decide)]
  unfold modelSplit47_52
  rw [modelIndexRight modelSplit47_49Length (i := 81) (by decide)]
  unfold modelSplit49_52
  rw [modelIndexLeft modelLeaf49Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1585 := by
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

end Chunk1994

namespace Chunk1995

def targetRow : Rows := [1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 568]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1586⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1586⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1586⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 624], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 1586⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1586⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 680], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1586⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 688], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 1586⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 712], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1586⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 720], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 1586⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 736], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 1586⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 568, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1586⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 568, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]⟩, 1586⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 568, 440], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]⟩, 1586⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1586]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1586) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 242) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 242) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexRight modelSplit42_47Length (i := 242) (by decide)]
  unfold modelSplit47_52
  rw [modelIndexRight modelSplit47_49Length (i := 82) (by decide)]
  unfold modelSplit49_52
  rw [modelIndexLeft modelLeaf49Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1586 := by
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

end Chunk1995

namespace Chunk1996

def targetRow : Rows := [1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 632]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1587⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1587⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 728], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1587⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 744], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1587⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 752], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 1587⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 632, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1587⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 632, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]⟩, 1587⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1587]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1587) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 243) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 243) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexRight modelSplit42_47Length (i := 243) (by decide)]
  unfold modelSplit47_52
  rw [modelIndexRight modelSplit47_49Length (i := 83) (by decide)]
  unfold modelSplit49_52
  rw [modelIndexLeft modelLeaf49Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1587 := by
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

end Chunk1996

namespace Chunk1997

def targetRow : Rows := [1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 760]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1588⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 760, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1588⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1588]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1588) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 244) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 244) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexRight modelSplit42_47Length (i := 244) (by decide)]
  unfold modelSplit47_52
  rw [modelIndexRight modelSplit47_49Length (i := 84) (by decide)]
  unfold modelSplit49_52
  rw [modelIndexLeft modelLeaf49Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1588 := by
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

end Chunk1997

namespace Chunk1998

def targetRow : Rows := [1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 768]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1589⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 520, 496], ⟨#v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]⟩, 1589⟩, #v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1589]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1589) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 245) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 245) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexRight modelSplit42_47Length (i := 245) (by decide)]
  unfold modelSplit47_52
  rw [modelIndexRight modelSplit47_49Length (i := 85) (by decide)]
  unfold modelSplit49_52
  rw [modelIndexLeft modelLeaf49Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1589 := by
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

end Chunk1998

namespace Chunk1999

def targetRow : Rows := [1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 776]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 776], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1590⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 784], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1590⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 800], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1590⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 832], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 1590⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 896], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 1590⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 536, 488], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]⟩, 1590⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 536, 496], ⟨#v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]⟩, 1590⟩, #v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1590]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1590) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 246) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 246) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexRight modelSplit42_47Length (i := 246) (by decide)]
  unfold modelSplit47_52
  rw [modelIndexRight modelSplit47_49Length (i := 86) (by decide)]
  unfold modelSplit49_52
  rw [modelIndexLeft modelLeaf49Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1590 := by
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

end Chunk1999

namespace Chunk2000

def targetRow : Rows := [1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 792]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1591⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 808], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1591⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 816], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1591⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 840], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1591⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 848], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 1591⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 864], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 1591⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 904], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1591⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 912], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 1591⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 928], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 1591⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 960], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 1591⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 568, 472], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]⟩, 1591⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 568, 488], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]⟩, 1591⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 568, 496], ⟨#v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]⟩, 1591⟩, #v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1591]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1591) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 247) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 247) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexRight modelSplit42_47Length (i := 247) (by decide)]
  unfold modelSplit47_52
  rw [modelIndexRight modelSplit47_49Length (i := 87) (by decide)]
  unfold modelSplit49_52
  rw [modelIndexLeft modelLeaf49Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1591 := by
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

end Chunk2000

namespace Chunk2001

def targetRow : Rows := [1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 824]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1592⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 856], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1592⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 872], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1592⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 880], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 1592⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 920], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1592⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 936], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1592⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 944], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 1592⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 968], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1592⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 976], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 1592⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 992], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 1592⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 632, 440], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]⟩, 1592⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 632, 472], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]⟩, 1592⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 632, 488], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]⟩, 1592⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 632, 496], ⟨#v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]⟩, 1592⟩, #v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1592]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1592) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 248) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 248) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexRight modelSplit42_47Length (i := 248) (by decide)]
  unfold modelSplit47_52
  rw [modelIndexRight modelSplit47_49Length (i := 88) (by decide)]
  unfold modelSplit49_52
  rw [modelIndexLeft modelLeaf49Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1592 := by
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

end Chunk2001

namespace Chunk2002

def targetRow : Rows := [1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 888]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1593⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 952], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1593⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 984], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1593⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 1000], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1593⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 1008], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 1593⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 760, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]⟩, 1593⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 760, 440], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]⟩, 1593⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 760, 472], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]⟩, 1593⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 760, 488], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]⟩, 1593⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 760, 496], ⟨#v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]⟩, 1593⟩, #v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1593]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1593) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 249) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 249) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexRight modelSplit42_47Length (i := 249) (by decide)]
  unfold modelSplit47_52
  rw [modelIndexRight modelSplit47_49Length (i := 89) (by decide)]
  unfold modelSplit49_52
  rw [modelIndexLeft modelLeaf49Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1593 := by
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

end Chunk2002

namespace Chunk2003

def targetRow : Rows := [1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 1272]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 1272], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1594⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 2296, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1594⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1594]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1594) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 250) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 250) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexRight modelSplit42_47Length (i := 250) (by decide)]
  unfold modelSplit47_52
  rw [modelIndexRight modelSplit47_49Length (i := 90) (by decide)]
  unfold modelSplit49_52
  rw [modelIndexLeft modelLeaf49Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1594 := by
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

end Chunk2003

namespace Chunk2004

def targetRow : Rows := [1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 1528]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 1528], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1595⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 2552, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1595⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 2552, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]⟩, 1595⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 2552, 440], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]⟩, 1595⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 2552, 472], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]⟩, 1595⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 2552, 488], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]⟩, 1595⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 2552, 496], ⟨#v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 11, 10]⟩, 1595⟩, #v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1595]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1595) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 251) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 251) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexRight modelSplit42_47Length (i := 251) (by decide)]
  unfold modelSplit47_52
  rw [modelIndexRight modelSplit47_49Length (i := 91) (by decide)]
  unfold modelSplit49_52
  rw [modelIndexLeft modelLeaf49Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1595 := by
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

end Chunk2004

namespace Chunk2005

def targetRow : Rows := [1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 1784]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 1784], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1596⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 2808, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1596⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1596]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1596) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 252) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 252) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexRight modelSplit42_47Length (i := 252) (by decide)]
  unfold modelSplit47_52
  rw [modelIndexRight modelSplit47_49Length (i := 92) (by decide)]
  unfold modelSplit49_52
  rw [modelIndexLeft modelLeaf49Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1596 := by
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

end Chunk2005

namespace Chunk2006

def targetRow : Rows := [1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 504]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1597⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1597]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1597) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 253) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 253) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexRight modelSplit42_47Length (i := 253) (by decide)]
  unfold modelSplit47_52
  rw [modelIndexRight modelSplit47_49Length (i := 93) (by decide)]
  unfold modelSplit49_52
  rw [modelIndexLeft modelLeaf49Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1597 := by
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

end Chunk2006

namespace Chunk2007

def targetRow : Rows := [1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1598⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1598⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1598]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1598) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 254) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 254) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexRight modelSplit42_47Length (i := 254) (by decide)]
  unfold modelSplit47_52
  rw [modelIndexRight modelSplit47_49Length (i := 94) (by decide)]
  unfold modelSplit49_52
  rw [modelIndexLeft modelLeaf49Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1598 := by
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

end Chunk2007

namespace Chunk2008

def targetRow : Rows := [1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 520]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1599⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1599⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1599⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 1599⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 640], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 1599⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 768], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]⟩, 1599⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 520, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1599⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1599]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1599) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 255) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 255) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexRight modelSplit42_47Length (i := 255) (by decide)]
  unfold modelSplit47_52
  rw [modelIndexRight modelSplit47_49Length (i := 95) (by decide)]
  unfold modelSplit49_52
  rw [modelIndexLeft modelLeaf49Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1599 := by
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

end Chunk2008

namespace Chunk2009

def targetRow : Rows := [1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 536]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1600⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1600⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 560], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1600⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1600⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 592], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 1600⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 608], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 1600⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1600⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 656], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 1600⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 672], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 1600⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 704], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 1600⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 776], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 1600⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 784], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 10, 11]⟩, 1600⟩, #v[0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 800], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 10, 11]⟩, 1600⟩, #v[0, 1, 2, 5, 8, 3, 4, 6, 7, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 832], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 10, 11]⟩, 1600⟩, #v[0, 1, 2, 6, 8, 3, 4, 5, 7, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 896], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 10, 11]⟩, 1600⟩, #v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 536, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1600⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1600]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1600) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 256) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 256) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexRight modelSplit42_47Length (i := 256) (by decide)]
  unfold modelSplit47_52
  rw [modelIndexRight modelSplit47_49Length (i := 96) (by decide)]
  unfold modelSplit49_52
  rw [modelIndexRight modelLeaf49Length (i := 32) (by decide)]
  unfold modelSplit50_52
  rw [modelIndexLeft modelLeaf50Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1600 := by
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

end Chunk2009

namespace Chunk2010

def targetRow : Rows := [1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 568]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1601⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1601⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1601⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 624], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 1601⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1601⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 680], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1601⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 688], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 1601⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 712], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1601⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 720], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 1601⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 736], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 1601⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 792], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 1601⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 808], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 1601⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 816], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 10, 11]⟩, 1601⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 840], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 1601⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 848], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 10, 11]⟩, 1601⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 864], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 10, 11]⟩, 1601⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1601]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1601) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 257) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 257) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexRight modelSplit42_47Length (i := 257) (by decide)]
  unfold modelSplit47_52
  rw [modelIndexRight modelSplit47_49Length (i := 97) (by decide)]
  unfold modelSplit49_52
  rw [modelIndexRight modelLeaf49Length (i := 33) (by decide)]
  unfold modelSplit50_52
  rw [modelIndexLeft modelLeaf50Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1601 := by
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

end Chunk2010

namespace Chunk2011

def targetRow : Rows := [1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 568]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 904], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 1601⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 912], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 10, 11]⟩, 1601⟩, #v[0, 1, 2, 4, 7, 8, 3, 5, 6, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 928], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 10, 11]⟩, 1601⟩, #v[0, 1, 2, 5, 7, 8, 3, 4, 6, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 960], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11]⟩, 1601⟩, #v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 568, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1601⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1601]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1601) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 257) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 257) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexRight modelSplit42_47Length (i := 257) (by decide)]
  unfold modelSplit47_52
  rw [modelIndexRight modelSplit47_49Length (i := 97) (by decide)]
  unfold modelSplit49_52
  rw [modelIndexRight modelLeaf49Length (i := 33) (by decide)]
  unfold modelSplit50_52
  rw [modelIndexLeft modelLeaf50Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1601 := by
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

end Chunk2011

namespace Chunk2012

def targetRow : Rows := [1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 632]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1602⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1602⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 728], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1602⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 744], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1602⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 752], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 1602⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 824], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1602⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 856], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 1602⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 872], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 1602⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 880], ⟨#v[0, 1, 2, 7, 3, 4, 5, 8, 6, 9, 10, 11]⟩, 1602⟩, #v[0, 1, 2, 4, 5, 6, 8, 3, 7, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 920], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1602⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 936], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 1602⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 944], ⟨#v[0, 1, 2, 7, 3, 4, 8, 5, 6, 9, 10, 11]⟩, 1602⟩, #v[0, 1, 2, 4, 5, 7, 8, 3, 6, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 968], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 1602⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 976], ⟨#v[0, 1, 2, 7, 3, 8, 4, 5, 6, 9, 10, 11]⟩, 1602⟩, #v[0, 1, 2, 4, 6, 7, 8, 3, 5, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 992], ⟨#v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 10, 11]⟩, 1602⟩, #v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 632, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1602⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1602]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1602) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 258) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 258) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexRight modelSplit42_47Length (i := 258) (by decide)]
  unfold modelSplit47_52
  rw [modelIndexRight modelSplit47_49Length (i := 98) (by decide)]
  unfold modelSplit49_52
  rw [modelIndexRight modelLeaf49Length (i := 34) (by decide)]
  unfold modelSplit50_52
  rw [modelIndexLeft modelLeaf50Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1602 := by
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

end Chunk2012

namespace Chunk2013

def targetRow : Rows := [1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 760]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1603⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1603⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 952], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1603⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 984], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 1603⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 1000], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 1603⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 1008], ⟨#v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11]⟩, 1603⟩, #v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 760, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1603⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1603]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1603) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 259) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 259) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexRight modelSplit42_47Length (i := 259) (by decide)]
  unfold modelSplit47_52
  rw [modelIndexRight modelSplit47_49Length (i := 99) (by decide)]
  unfold modelSplit49_52
  rw [modelIndexRight modelLeaf49Length (i := 35) (by decide)]
  unfold modelSplit50_52
  rw [modelIndexLeft modelLeaf50Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1603 := by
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

end Chunk2013

namespace Chunk2014

def targetRow : Rows := [1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 1528]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 1528], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1604⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 2552, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1604⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1604]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1604) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 260) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 260) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexRight modelSplit42_47Length (i := 260) (by decide)]
  unfold modelSplit47_52
  rw [modelIndexRight modelSplit47_49Length (i := 100) (by decide)]
  unfold modelSplit49_52
  rw [modelIndexRight modelLeaf49Length (i := 36) (by decide)]
  unfold modelSplit50_52
  rw [modelIndexLeft modelLeaf50Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1604 := by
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

end Chunk2014

namespace Chunk2015

def targetRow : Rows := [1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1016, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1605⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1605]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1605) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 261) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexLeft modelSplit42_52Length (i := 261) (by decide)]
  unfold modelSplit42_52
  rw [modelIndexRight modelSplit42_47Length (i := 261) (by decide)]
  unfold modelSplit47_52
  rw [modelIndexRight modelSplit47_49Length (i := 101) (by decide)]
  unfold modelSplit49_52
  rw [modelIndexRight modelLeaf49Length (i := 37) (by decide)]
  unfold modelSplit50_52
  rw [modelIndexLeft modelLeaf50Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1605 := by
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

end Chunk2015

#print axioms Chunk1992.target_located
#print axioms Chunk1992.route_verified
#print axioms Chunk1993.target_located
#print axioms Chunk1993.route_verified
#print axioms Chunk1994.target_located
#print axioms Chunk1994.route_verified
#print axioms Chunk1995.target_located
#print axioms Chunk1995.route_verified
#print axioms Chunk1996.target_located
#print axioms Chunk1996.route_verified
#print axioms Chunk1997.target_located
#print axioms Chunk1997.route_verified
#print axioms Chunk1998.target_located
#print axioms Chunk1998.route_verified
#print axioms Chunk1999.target_located
#print axioms Chunk1999.route_verified
#print axioms Chunk2000.target_located
#print axioms Chunk2000.route_verified
#print axioms Chunk2001.target_located
#print axioms Chunk2001.route_verified
#print axioms Chunk2002.target_located
#print axioms Chunk2002.route_verified
#print axioms Chunk2003.target_located
#print axioms Chunk2003.route_verified
#print axioms Chunk2004.target_located
#print axioms Chunk2004.route_verified
#print axioms Chunk2005.target_located
#print axioms Chunk2005.route_verified
#print axioms Chunk2006.target_located
#print axioms Chunk2006.route_verified
#print axioms Chunk2007.target_located
#print axioms Chunk2007.route_verified
#print axioms Chunk2008.target_located
#print axioms Chunk2008.route_verified
#print axioms Chunk2009.target_located
#print axioms Chunk2009.route_verified
#print axioms Chunk2010.target_located
#print axioms Chunk2010.route_verified
#print axioms Chunk2011.target_located
#print axioms Chunk2011.route_verified
#print axioms Chunk2012.target_located
#print axioms Chunk2012.route_verified
#print axioms Chunk2013.target_located
#print axioms Chunk2013.route_verified
#print axioms Chunk2014.target_located
#print axioms Chunk2014.route_verified
#print axioms Chunk2015.target_located
#print axioms Chunk2015.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
