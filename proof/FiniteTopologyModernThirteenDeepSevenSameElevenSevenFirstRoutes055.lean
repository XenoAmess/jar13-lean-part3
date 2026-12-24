module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk1320

def targetRow : Rows := [2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1219⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1219⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1219⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1219⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1219⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1219⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1219⟩, #v[0, 2, 1, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1219⟩, #v[0, 2, 1, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1219⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1219⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1219⟩, #v[1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1219⟩, #v[1, 2, 0, 3, 4, 5, 6, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1219]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1219) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1219) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 387) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 387) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 195) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 99) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 35) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1219 := by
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

end Chunk1320

namespace Chunk1321

def targetRow : Rows := [2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 384]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1220⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1220⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1220⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1220⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1220⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1220⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1220⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1220⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1220⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1220⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1220⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1220⟩, #v[0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1220⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1220⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1220⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1220⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1220]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1220) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1220) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 388) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 388) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 196) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 100) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 36) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1220 := by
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

end Chunk1321

namespace Chunk1322

def targetRow : Rows := [2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 384]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1220⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1220⟩, #v[1, 2, 0, 3, 4, 5, 6, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1220]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1220) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1220) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 388) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 388) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 196) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 100) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 36) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1220 := by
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

end Chunk1322

namespace Chunk1323

def targetRow : Rows := [2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 400]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1221⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1221⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1221⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1221⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 1221⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 1221⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1221⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 1, 2, 3, 5, 4, 6, 9, 7, 8, 10, 11]⟩, 1221⟩, #v[0, 1, 2, 3, 5, 4, 6, 8, 9, 7, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 1, 2, 3, 5, 6, 4, 9, 7, 8, 10, 11]⟩, 1221⟩, #v[0, 1, 2, 3, 6, 4, 5, 8, 9, 7, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1221⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 1221⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 9, 10, 8, 11]⟩, 1221⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1221⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 1, 2, 3, 5, 4, 6, 9, 7, 10, 8, 11]⟩, 1221⟩, #v[0, 1, 2, 3, 5, 4, 6, 8, 10, 7, 9, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 1, 2, 3, 5, 6, 4, 9, 7, 10, 8, 11]⟩, 1221⟩, #v[0, 1, 2, 3, 6, 4, 5, 8, 10, 7, 9, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1221⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1221]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1221) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1221) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 389) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 389) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 197) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 101) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 37) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1221 := by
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

end Chunk1323

namespace Chunk1324

def targetRow : Rows := [2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 400]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 2, 3, 5, 4, 6, 9, 10, 7, 8, 11]⟩, 1221⟩, #v[0, 1, 2, 3, 5, 4, 6, 9, 10, 7, 8, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 2, 3, 5, 6, 4, 9, 10, 7, 8, 11]⟩, 1221⟩, #v[0, 1, 2, 3, 6, 4, 5, 9, 10, 7, 8, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1221⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1221⟩, #v[0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 2, 1, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1221⟩, #v[0, 2, 1, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1221⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 1221⟩, #v[0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 2, 1, 3, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 1221⟩, #v[0, 2, 1, 3, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1221⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 2, 1, 3, 5, 4, 6, 9, 7, 8, 10, 11]⟩, 1221⟩, #v[0, 2, 1, 3, 5, 4, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 2, 1, 3, 5, 6, 4, 9, 7, 8, 10, 11]⟩, 1221⟩, #v[0, 2, 1, 3, 6, 4, 5, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1221⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 2, 1, 3, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 1221⟩, #v[0, 2, 1, 3, 5, 4, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 2, 1, 3, 5, 6, 4, 7, 9, 10, 8, 11]⟩, 1221⟩, #v[0, 2, 1, 3, 6, 4, 5, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1221⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 2, 1, 3, 5, 4, 6, 9, 7, 10, 8, 11]⟩, 1221⟩, #v[0, 2, 1, 3, 5, 4, 6, 8, 10, 7, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1221]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1221) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1221) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 389) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 389) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 197) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 101) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 37) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1221 := by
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

end Chunk1324

namespace Chunk1325

def targetRow : Rows := [2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 400]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 2, 1, 3, 5, 6, 4, 9, 7, 10, 8, 11]⟩, 1221⟩, #v[0, 2, 1, 3, 6, 4, 5, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1221⟩, #v[0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 2, 1, 3, 5, 4, 6, 9, 10, 7, 8, 11]⟩, 1221⟩, #v[0, 2, 1, 3, 5, 4, 6, 9, 10, 7, 8, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 2, 1, 3, 5, 6, 4, 9, 10, 7, 8, 11]⟩, 1221⟩, #v[0, 2, 1, 3, 6, 4, 5, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1221⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[2, 0, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1221⟩, #v[1, 2, 0, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[2, 0, 1, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1221⟩, #v[1, 2, 0, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1221⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[2, 0, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 1221⟩, #v[1, 2, 0, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[2, 0, 1, 3, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 1221⟩, #v[1, 2, 0, 3, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1221⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[2, 0, 1, 3, 5, 4, 6, 9, 7, 8, 10, 11]⟩, 1221⟩, #v[1, 2, 0, 3, 5, 4, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[2, 0, 1, 3, 5, 6, 4, 9, 7, 8, 10, 11]⟩, 1221⟩, #v[1, 2, 0, 3, 6, 4, 5, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1221⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[2, 0, 1, 3, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 1221⟩, #v[1, 2, 0, 3, 5, 4, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[2, 0, 1, 3, 5, 6, 4, 7, 9, 10, 8, 11]⟩, 1221⟩, #v[1, 2, 0, 3, 6, 4, 5, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1221]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1221) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1221) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 389) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 389) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 197) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 101) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 37) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1221 := by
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

end Chunk1325

namespace Chunk1326

def targetRow : Rows := [2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 400]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1221⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[2, 0, 1, 3, 5, 4, 6, 9, 7, 10, 8, 11]⟩, 1221⟩, #v[1, 2, 0, 3, 5, 4, 6, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[2, 0, 1, 3, 5, 6, 4, 9, 7, 10, 8, 11]⟩, 1221⟩, #v[1, 2, 0, 3, 6, 4, 5, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1221⟩, #v[1, 2, 0, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[2, 0, 1, 3, 5, 4, 6, 9, 10, 7, 8, 11]⟩, 1221⟩, #v[1, 2, 0, 3, 5, 4, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[2, 0, 1, 3, 5, 6, 4, 9, 10, 7, 8, 11]⟩, 1221⟩, #v[1, 2, 0, 3, 6, 4, 5, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1221]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1221) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1221) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 389) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 389) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 197) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 101) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 37) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1221 := by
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

end Chunk1326

namespace Chunk1327

def targetRow : Rows := [2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 432]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1222⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1222⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1222⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1222⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 1222⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]⟩, 1222⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1222⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[0, 1, 2, 3, 4, 6, 5, 9, 7, 8, 10, 11]⟩, 1222⟩, #v[0, 1, 2, 3, 4, 6, 5, 8, 9, 7, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 1, 2, 3, 6, 4, 5, 9, 7, 8, 10, 11]⟩, 1222⟩, #v[0, 1, 2, 3, 5, 6, 4, 8, 9, 7, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1222⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8, 11]⟩, 1222⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 9, 10, 8, 11]⟩, 1222⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1222⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[0, 1, 2, 3, 4, 6, 5, 9, 7, 10, 8, 11]⟩, 1222⟩, #v[0, 1, 2, 3, 4, 6, 5, 8, 10, 7, 9, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 1, 2, 3, 6, 4, 5, 9, 7, 10, 8, 11]⟩, 1222⟩, #v[0, 1, 2, 3, 5, 6, 4, 8, 10, 7, 9, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1222⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1222]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1222) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1222) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 390) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 390) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 198) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 102) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 38) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1222 := by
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

end Chunk1327

namespace Chunk1328

def targetRow : Rows := [2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 432]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[0, 1, 2, 3, 4, 6, 5, 9, 10, 7, 8, 11]⟩, 1222⟩, #v[0, 1, 2, 3, 4, 6, 5, 9, 10, 7, 8, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 1, 2, 3, 6, 4, 5, 9, 10, 7, 8, 11]⟩, 1222⟩, #v[0, 1, 2, 3, 5, 6, 4, 9, 10, 7, 8, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1222⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1222⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 2, 1, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1222⟩, #v[0, 2, 1, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1222⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 1222⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 2, 1, 3, 6, 4, 5, 7, 9, 8, 10, 11]⟩, 1222⟩, #v[0, 2, 1, 3, 5, 6, 4, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1222⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[0, 2, 1, 3, 4, 6, 5, 9, 7, 8, 10, 11]⟩, 1222⟩, #v[0, 2, 1, 3, 4, 6, 5, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 2, 1, 3, 6, 4, 5, 9, 7, 8, 10, 11]⟩, 1222⟩, #v[0, 2, 1, 3, 5, 6, 4, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1222⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 9, 10, 8, 11]⟩, 1222⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 2, 1, 3, 6, 4, 5, 7, 9, 10, 8, 11]⟩, 1222⟩, #v[0, 2, 1, 3, 5, 6, 4, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1222⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[0, 2, 1, 3, 4, 6, 5, 9, 7, 10, 8, 11]⟩, 1222⟩, #v[0, 2, 1, 3, 4, 6, 5, 8, 10, 7, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1222]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1222) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1222) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 390) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 390) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 198) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 102) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 38) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1222 := by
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

end Chunk1328

namespace Chunk1329

def targetRow : Rows := [2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 432]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 2, 1, 3, 6, 4, 5, 9, 7, 10, 8, 11]⟩, 1222⟩, #v[0, 2, 1, 3, 5, 6, 4, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1222⟩, #v[0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[0, 2, 1, 3, 4, 6, 5, 9, 10, 7, 8, 11]⟩, 1222⟩, #v[0, 2, 1, 3, 4, 6, 5, 9, 10, 7, 8, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 2, 1, 3, 6, 4, 5, 9, 10, 7, 8, 11]⟩, 1222⟩, #v[0, 2, 1, 3, 5, 6, 4, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1222⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[2, 0, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1222⟩, #v[1, 2, 0, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[2, 0, 1, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1222⟩, #v[1, 2, 0, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1222⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[2, 0, 1, 3, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 1222⟩, #v[1, 2, 0, 3, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[2, 0, 1, 3, 6, 4, 5, 7, 9, 8, 10, 11]⟩, 1222⟩, #v[1, 2, 0, 3, 5, 6, 4, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1222⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[2, 0, 1, 3, 4, 6, 5, 9, 7, 8, 10, 11]⟩, 1222⟩, #v[1, 2, 0, 3, 4, 6, 5, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[2, 0, 1, 3, 6, 4, 5, 9, 7, 8, 10, 11]⟩, 1222⟩, #v[1, 2, 0, 3, 5, 6, 4, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1222⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[2, 0, 1, 3, 4, 6, 5, 7, 9, 10, 8, 11]⟩, 1222⟩, #v[1, 2, 0, 3, 4, 6, 5, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[2, 0, 1, 3, 6, 4, 5, 7, 9, 10, 8, 11]⟩, 1222⟩, #v[1, 2, 0, 3, 5, 6, 4, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1222]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1222) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1222) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 390) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 390) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 198) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 102) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 38) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1222 := by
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

end Chunk1329

namespace Chunk1330

def targetRow : Rows := [2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 432]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1222⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[2, 0, 1, 3, 4, 6, 5, 9, 7, 10, 8, 11]⟩, 1222⟩, #v[1, 2, 0, 3, 4, 6, 5, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[2, 0, 1, 3, 6, 4, 5, 9, 7, 10, 8, 11]⟩, 1222⟩, #v[1, 2, 0, 3, 5, 6, 4, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1222⟩, #v[1, 2, 0, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[2, 0, 1, 3, 4, 6, 5, 9, 10, 7, 8, 11]⟩, 1222⟩, #v[1, 2, 0, 3, 4, 6, 5, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[2, 0, 1, 3, 6, 4, 5, 9, 10, 7, 8, 11]⟩, 1222⟩, #v[1, 2, 0, 3, 5, 6, 4, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1222]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1222) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1222) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 390) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 390) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 198) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 102) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 38) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1222 := by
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

end Chunk1330

namespace Chunk1331

def targetRow : Rows := [2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 496]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1223⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1223⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1223⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1223⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1223⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1223⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1223⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1223⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1223⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1223⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1223⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1223⟩, #v[0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1223⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1223⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1223⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1223⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1223]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1223) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1223) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 391) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 391) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 199) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 103) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 39) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1223 := by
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

end Chunk1331

namespace Chunk1332

def targetRow : Rows := [2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 496]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1223⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1223⟩, #v[1, 2, 0, 3, 4, 5, 6, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1223]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1223) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1223) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 391) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 391) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 199) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 103) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 39) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1223 := by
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

end Chunk1332

namespace Chunk1333

def targetRow : Rows := [2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 896]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1224⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1224⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1224⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1224⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1224⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1224⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1224⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 2, 1, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1224⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1224⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1224⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1224⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[2, 0, 1, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1224⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 9, 10, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1224]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1224) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1224) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 392) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 392) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 200) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 104) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 40) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1224 := by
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

end Chunk1333

namespace Chunk1334

def targetRow : Rows := [2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 912]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1225⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1225⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1225⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1225⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 1225⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 10, 9, 11]⟩, 1225⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1225⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 1225⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 10, 8, 9, 11]⟩, 1225⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 10, 8, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1225⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 1, 2, 3, 5, 4, 6, 10, 7, 8, 9, 11]⟩, 1225⟩, #v[0, 1, 2, 3, 5, 4, 6, 8, 9, 10, 7, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 1, 2, 3, 5, 6, 4, 10, 7, 8, 9, 11]⟩, 1225⟩, #v[0, 1, 2, 3, 6, 4, 5, 8, 9, 10, 7, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1225⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1225⟩, #v[0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 2, 1, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1225⟩, #v[0, 2, 1, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1225⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1225]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1225) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1225) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 393) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 393) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 201) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 105) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 41) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1225 := by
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

end Chunk1334

namespace Chunk1335

def targetRow : Rows := [2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 912]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 2, 1, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 1225⟩, #v[0, 2, 1, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 2, 1, 3, 5, 6, 4, 7, 8, 10, 9, 11]⟩, 1225⟩, #v[0, 2, 1, 3, 6, 4, 5, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1225⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 2, 1, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 1225⟩, #v[0, 2, 1, 3, 5, 4, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 2, 1, 3, 5, 6, 4, 7, 10, 8, 9, 11]⟩, 1225⟩, #v[0, 2, 1, 3, 6, 4, 5, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[0, 2, 1, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1225⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 2, 1, 3, 5, 4, 6, 10, 7, 8, 9, 11]⟩, 1225⟩, #v[0, 2, 1, 3, 5, 4, 6, 8, 9, 10, 7, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 2, 1, 3, 5, 6, 4, 10, 7, 8, 9, 11]⟩, 1225⟩, #v[0, 2, 1, 3, 6, 4, 5, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1225⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[2, 0, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1225⟩, #v[1, 2, 0, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[2, 0, 1, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1225⟩, #v[1, 2, 0, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1225⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[2, 0, 1, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 1225⟩, #v[1, 2, 0, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[2, 0, 1, 3, 5, 6, 4, 7, 8, 10, 9, 11]⟩, 1225⟩, #v[1, 2, 0, 3, 6, 4, 5, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1225⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[2, 0, 1, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 1225⟩, #v[1, 2, 0, 3, 5, 4, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1225]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1225) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1225) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 393) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 393) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 201) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 105) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 41) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1225 := by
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

end Chunk1335

namespace Chunk1336

def targetRow : Rows := [2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 912]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[2, 0, 1, 3, 5, 6, 4, 7, 10, 8, 9, 11]⟩, 1225⟩, #v[1, 2, 0, 3, 6, 4, 5, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[2, 0, 1, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1225⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[2, 0, 1, 3, 5, 4, 6, 10, 7, 8, 9, 11]⟩, 1225⟩, #v[1, 2, 0, 3, 5, 4, 6, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[2, 0, 1, 3, 5, 6, 4, 10, 7, 8, 9, 11]⟩, 1225⟩, #v[1, 2, 0, 3, 6, 4, 5, 8, 9, 10, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1225]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1225) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1225) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 393) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 393) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 201) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 105) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 41) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1225 := by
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

end Chunk1336

namespace Chunk1337

def targetRow : Rows := [2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 944]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1226⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1226⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1226⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1226⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 1226⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]⟩, 1226⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1226⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 10, 8, 9, 11]⟩, 1226⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 10, 8, 9, 11]⟩, 1226⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 9, 10, 8, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1226⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[0, 1, 2, 3, 4, 6, 5, 10, 7, 8, 9, 11]⟩, 1226⟩, #v[0, 1, 2, 3, 4, 6, 5, 8, 9, 10, 7, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[0, 1, 2, 3, 6, 4, 5, 10, 7, 8, 9, 11]⟩, 1226⟩, #v[0, 1, 2, 3, 5, 6, 4, 8, 9, 10, 7, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1226⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1226⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[0, 2, 1, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1226⟩, #v[0, 2, 1, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1226⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1226]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1226) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1226) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 394) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 394) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 202) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 106) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 42) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1226 := by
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

end Chunk1337

namespace Chunk1338

def targetRow : Rows := [2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 944]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 1226⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[0, 2, 1, 3, 6, 4, 5, 7, 8, 10, 9, 11]⟩, 1226⟩, #v[0, 2, 1, 3, 5, 6, 4, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1226⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 10, 8, 9, 11]⟩, 1226⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[0, 2, 1, 3, 6, 4, 5, 7, 10, 8, 9, 11]⟩, 1226⟩, #v[0, 2, 1, 3, 5, 6, 4, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[0, 2, 1, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1226⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[0, 2, 1, 3, 4, 6, 5, 10, 7, 8, 9, 11]⟩, 1226⟩, #v[0, 2, 1, 3, 4, 6, 5, 8, 9, 10, 7, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[0, 2, 1, 3, 6, 4, 5, 10, 7, 8, 9, 11]⟩, 1226⟩, #v[0, 2, 1, 3, 5, 6, 4, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1226⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[2, 0, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1226⟩, #v[1, 2, 0, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[2, 0, 1, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1226⟩, #v[1, 2, 0, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1226⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[2, 0, 1, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 1226⟩, #v[1, 2, 0, 3, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[2, 0, 1, 3, 6, 4, 5, 7, 8, 10, 9, 11]⟩, 1226⟩, #v[1, 2, 0, 3, 5, 6, 4, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1226⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[2, 0, 1, 3, 4, 6, 5, 7, 10, 8, 9, 11]⟩, 1226⟩, #v[1, 2, 0, 3, 4, 6, 5, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1226]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1226) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1226) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 394) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 394) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 202) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 106) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 42) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1226 := by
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

end Chunk1338

namespace Chunk1339

def targetRow : Rows := [2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 944]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[2, 0, 1, 3, 6, 4, 5, 7, 10, 8, 9, 11]⟩, 1226⟩, #v[1, 2, 0, 3, 5, 6, 4, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[2, 0, 1, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1226⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[2, 0, 1, 3, 4, 6, 5, 10, 7, 8, 9, 11]⟩, 1226⟩, #v[1, 2, 0, 3, 4, 6, 5, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[2, 0, 1, 3, 6, 4, 5, 10, 7, 8, 9, 11]⟩, 1226⟩, #v[1, 2, 0, 3, 5, 6, 4, 8, 9, 10, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1226]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1226) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1226) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 394) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 394) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 202) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 106) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 42) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1226 := by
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

end Chunk1339

namespace Chunk1340

def targetRow : Rows := [2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1008]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1008], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1227⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1227⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1776], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1227⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1904], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1227⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1008], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1227⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1520], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1227⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1776], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1227⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1904], ⟨#v[0, 2, 1, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1227⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1008], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1227⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1520], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1227⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1776], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1227⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1904], ⟨#v[2, 0, 1, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1227⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 9, 10, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1227]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1227) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1227) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 395) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 395) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 203) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 107) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 43) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1227 := by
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

end Chunk1340

namespace Chunk1341

def targetRow : Rows := [2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1920]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1228⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1228⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1228⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1228]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1228) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1228) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 396) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 396) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 204) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 108) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 44) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1228 := by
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

end Chunk1341

namespace Chunk1342

def targetRow : Rows := [2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1936]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1936], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1229⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1229⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1229⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1936], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1229⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1229⟩, #v[0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[0, 2, 1, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1229⟩, #v[0, 2, 1, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1936], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1229⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[2, 0, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1229⟩, #v[1, 2, 0, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[2, 0, 1, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1229⟩, #v[1, 2, 0, 3, 6, 4, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1229]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1229) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1229) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 397) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 397) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 205) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 109) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 45) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1229 := by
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

end Chunk1342

namespace Chunk1343

def targetRow : Rows := [2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1968]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1968], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1230⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 2000], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1230⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 2016], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1230⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1968], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1230⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 2000], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1230⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 2016], ⟨#v[0, 2, 1, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1230⟩, #v[0, 2, 1, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1968], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1230⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 2000], ⟨#v[2, 0, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1230⟩, #v[1, 2, 0, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 2016], ⟨#v[2, 0, 1, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1230⟩, #v[1, 2, 0, 3, 5, 6, 4, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1230]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1230) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1230) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 398) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 398) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 206) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 110) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 46) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1230 := by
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

end Chunk1343

#print axioms Chunk1320.target_located
#print axioms Chunk1320.route_verified
#print axioms Chunk1321.target_located
#print axioms Chunk1321.route_verified
#print axioms Chunk1322.target_located
#print axioms Chunk1322.route_verified
#print axioms Chunk1323.target_located
#print axioms Chunk1323.route_verified
#print axioms Chunk1324.target_located
#print axioms Chunk1324.route_verified
#print axioms Chunk1325.target_located
#print axioms Chunk1325.route_verified
#print axioms Chunk1326.target_located
#print axioms Chunk1326.route_verified
#print axioms Chunk1327.target_located
#print axioms Chunk1327.route_verified
#print axioms Chunk1328.target_located
#print axioms Chunk1328.route_verified
#print axioms Chunk1329.target_located
#print axioms Chunk1329.route_verified
#print axioms Chunk1330.target_located
#print axioms Chunk1330.route_verified
#print axioms Chunk1331.target_located
#print axioms Chunk1331.route_verified
#print axioms Chunk1332.target_located
#print axioms Chunk1332.route_verified
#print axioms Chunk1333.target_located
#print axioms Chunk1333.route_verified
#print axioms Chunk1334.target_located
#print axioms Chunk1334.route_verified
#print axioms Chunk1335.target_located
#print axioms Chunk1335.route_verified
#print axioms Chunk1336.target_located
#print axioms Chunk1336.route_verified
#print axioms Chunk1337.target_located
#print axioms Chunk1337.route_verified
#print axioms Chunk1338.target_located
#print axioms Chunk1338.route_verified
#print axioms Chunk1339.target_located
#print axioms Chunk1339.route_verified
#print axioms Chunk1340.target_located
#print axioms Chunk1340.route_verified
#print axioms Chunk1341.target_located
#print axioms Chunk1341.route_verified
#print axioms Chunk1342.target_located
#print axioms Chunk1342.route_verified
#print axioms Chunk1343.target_located
#print axioms Chunk1343.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
