module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0336

def targetRow : Rows := [2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 316⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[316]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 316) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 316) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 316) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 316) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 124) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 28) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexLeft modelLeaf09Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 316 := by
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

end Chunk0336

namespace Chunk0337

def targetRow : Rows := [2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 317⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 317⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 317⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 317⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[317]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 317) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 317) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 317) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 317) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 125) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 29) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexLeft modelLeaf09Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 317 := by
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

end Chunk0337

namespace Chunk0338

def targetRow : Rows := [2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 318⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 318⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 318⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 318⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 318⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 318⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[318]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 318) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 318) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 318) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 318) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 126) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 30) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexLeft modelLeaf09Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 318 := by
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

end Chunk0338

namespace Chunk0339

def targetRow : Rows := [2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 319⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 319⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 319⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 319⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[319]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 319) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 319) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 319) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 319) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 127) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 31) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexLeft modelLeaf09Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 319 := by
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

end Chunk0339

namespace Chunk0340

def targetRow : Rows := [2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 320⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[320]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 320) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 320) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 320) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 320) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 128) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 32) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 32) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 320 := by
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

end Chunk0340

namespace Chunk0341

def targetRow : Rows := [2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 321⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[321]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 321) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 321) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 321) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 321) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 129) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 33) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 33) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 321 := by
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

end Chunk0341

namespace Chunk0342

def targetRow : Rows := [2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 1040]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 322⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 322⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 322⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 322⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[322]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 322) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 322) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 322) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 322) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 130) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 34) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 34) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 322 := by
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

end Chunk0342

namespace Chunk0343

def targetRow : Rows := [2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 1072]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 323⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 323⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 323⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 323⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 323⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 323⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[323]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 323) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 323) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 323) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 323) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 131) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 35) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 35) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 323 := by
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

end Chunk0343

namespace Chunk0344

def targetRow : Rows := [2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 1136]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 324⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 324⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 324⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2032, 1008, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 324⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[324]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 324) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 324) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 324) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 324) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 132) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 36) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 36) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 324 := by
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

end Chunk0344

namespace Chunk0345

def targetRow : Rows := [2032, 1008, 3312, 3840, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1008, 3312, 3840, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 325⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[325]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 325) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 325) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 325) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 325) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 133) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 37) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 37) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 325 := by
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

end Chunk0345

namespace Chunk0346

def targetRow : Rows := [2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 326⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 326⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[326]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 326) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 326) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 326) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 326) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 134) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 38) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 38) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 326 := by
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

end Chunk0346

namespace Chunk0347

def targetRow : Rows := [2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 327⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 327⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 327⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 327⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 327⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 327⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 2, 1, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 327⟩, #v[0, 2, 1, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 2, 1, 3, 5, 6, 4, 7, 8, 10, 9, 11]⟩, 327⟩, #v[0, 2, 1, 3, 6, 4, 5, 7, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 2, 1, 3, 5, 6, 7, 4, 8, 10, 9, 11]⟩, 327⟩, #v[0, 2, 1, 3, 7, 4, 5, 6, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 2, 1, 3, 5, 6, 7, 8, 4, 10, 9, 11]⟩, 327⟩, #v[0, 2, 1, 3, 8, 4, 5, 6, 7, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[327]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 327) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 327) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 327) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 327) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 135) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 39) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 39) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 327 := by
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

end Chunk0347

namespace Chunk0348

def targetRow : Rows := [2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 328⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 328⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 328⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 328⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 328⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 328⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 328⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 328⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 328⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 328⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 328⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 328⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 2, 1, 3, 6, 4, 5, 7, 8, 10, 9, 11]⟩, 328⟩, #v[0, 2, 1, 3, 5, 6, 4, 7, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 2, 1, 3, 4, 6, 7, 5, 8, 10, 9, 11]⟩, 328⟩, #v[0, 2, 1, 3, 4, 7, 5, 6, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 2, 1, 3, 6, 4, 7, 5, 8, 10, 9, 11]⟩, 328⟩, #v[0, 2, 1, 3, 5, 7, 4, 6, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 2, 1, 3, 6, 7, 4, 5, 8, 10, 9, 11]⟩, 328⟩, #v[0, 2, 1, 3, 6, 7, 4, 5, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[328]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 328) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 328) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 328) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 328) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 136) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 40) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 40) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 328 := by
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

end Chunk0348

namespace Chunk0349

def targetRow : Rows := [2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[0, 2, 1, 3, 4, 6, 7, 8, 5, 10, 9, 11]⟩, 328⟩, #v[0, 2, 1, 3, 4, 8, 5, 6, 7, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 2, 1, 3, 6, 4, 7, 8, 5, 10, 9, 11]⟩, 328⟩, #v[0, 2, 1, 3, 5, 8, 4, 6, 7, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 2, 1, 3, 6, 7, 4, 8, 5, 10, 9, 11]⟩, 328⟩, #v[0, 2, 1, 3, 6, 8, 4, 5, 7, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 2, 1, 3, 6, 7, 8, 4, 5, 10, 9, 11]⟩, 328⟩, #v[0, 2, 1, 3, 7, 8, 4, 5, 6, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[328]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 328) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 328) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 328) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 328) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 136) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 40) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 40) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 328 := by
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

end Chunk0349

namespace Chunk0350

def targetRow : Rows := [2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 329⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 329⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 329⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 329⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 329⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 329⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 329⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 329⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 329⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 329⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 329⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 329⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[0, 2, 1, 3, 4, 7, 5, 6, 8, 10, 9, 11]⟩, 329⟩, #v[0, 2, 1, 3, 4, 6, 7, 5, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 2, 1, 3, 7, 4, 5, 6, 8, 10, 9, 11]⟩, 329⟩, #v[0, 2, 1, 3, 5, 6, 7, 4, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[0, 2, 1, 3, 4, 5, 7, 8, 6, 10, 9, 11]⟩, 329⟩, #v[0, 2, 1, 3, 4, 5, 8, 6, 7, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[0, 2, 1, 3, 4, 7, 5, 8, 6, 10, 9, 11]⟩, 329⟩, #v[0, 2, 1, 3, 4, 6, 8, 5, 7, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[329]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 329) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 329) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 329) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 329) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 137) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 41) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 41) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 329 := by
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

end Chunk0350

namespace Chunk0351

def targetRow : Rows := [2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 2, 1, 3, 7, 4, 5, 8, 6, 10, 9, 11]⟩, 329⟩, #v[0, 2, 1, 3, 5, 6, 8, 4, 7, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[0, 2, 1, 3, 4, 7, 8, 5, 6, 10, 9, 11]⟩, 329⟩, #v[0, 2, 1, 3, 4, 7, 8, 5, 6, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 2, 1, 3, 7, 4, 8, 5, 6, 10, 9, 11]⟩, 329⟩, #v[0, 2, 1, 3, 5, 7, 8, 4, 6, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 2, 1, 3, 7, 8, 4, 5, 6, 10, 9, 11]⟩, 329⟩, #v[0, 2, 1, 3, 6, 7, 8, 4, 5, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[329]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 329) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 329) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 329) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 329) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 137) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 41) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 41) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 329 := by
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

end Chunk0351

namespace Chunk0352

def targetRow : Rows := [2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 330⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 330⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 330⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 330⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 330⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 330⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 10, 9, 11]⟩, 330⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[0, 2, 1, 3, 4, 5, 8, 6, 7, 10, 9, 11]⟩, 330⟩, #v[0, 2, 1, 3, 4, 5, 7, 8, 6, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[0, 2, 1, 3, 4, 8, 5, 6, 7, 10, 9, 11]⟩, 330⟩, #v[0, 2, 1, 3, 4, 6, 7, 8, 5, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 2, 1, 3, 8, 4, 5, 6, 7, 10, 9, 11]⟩, 330⟩, #v[0, 2, 1, 3, 5, 6, 7, 8, 4, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[330]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 330) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 330) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 330) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 330) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 138) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 42) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 42) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 330 := by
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

end Chunk0352

namespace Chunk0353

def targetRow : Rows := [2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 496]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 331⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 331⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[331]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 331) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 331) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 331) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 331) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 139) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 43) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 43) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 331 := by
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

end Chunk0353

namespace Chunk0354

def targetRow : Rows := [2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 332⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 332⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[332]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 332) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 332) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 332) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 332) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 140) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 44) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 44) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 332 := by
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

end Chunk0354

namespace Chunk0355

def targetRow : Rows := [2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1040]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 333⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 333⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 333⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 333⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 333⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 333⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 2, 1, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 333⟩, #v[0, 2, 1, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 2, 1, 3, 5, 6, 4, 7, 8, 10, 9, 11]⟩, 333⟩, #v[0, 2, 1, 3, 6, 4, 5, 7, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 2, 1, 3, 5, 6, 7, 4, 8, 10, 9, 11]⟩, 333⟩, #v[0, 2, 1, 3, 7, 4, 5, 6, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 2, 1, 3, 5, 6, 7, 8, 4, 10, 9, 11]⟩, 333⟩, #v[0, 2, 1, 3, 8, 4, 5, 6, 7, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[333]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 333) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 333) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 333) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 333) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 141) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 45) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 45) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 333 := by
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

end Chunk0355

namespace Chunk0356

def targetRow : Rows := [2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1072]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 334⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 334⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 334⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 334⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 334⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 334⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 334⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 334⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 334⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 334⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 334⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 334⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[0, 2, 1, 3, 6, 4, 5, 7, 8, 10, 9, 11]⟩, 334⟩, #v[0, 2, 1, 3, 5, 6, 4, 7, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[0, 2, 1, 3, 4, 6, 7, 5, 8, 10, 9, 11]⟩, 334⟩, #v[0, 2, 1, 3, 4, 7, 5, 6, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 2, 1, 3, 6, 4, 7, 5, 8, 10, 9, 11]⟩, 334⟩, #v[0, 2, 1, 3, 5, 7, 4, 6, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 2, 1, 3, 6, 7, 4, 5, 8, 10, 9, 11]⟩, 334⟩, #v[0, 2, 1, 3, 6, 7, 4, 5, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[334]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 334) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 334) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 334) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 334) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 142) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 46) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 46) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 334 := by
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

end Chunk0356

namespace Chunk0357

def targetRow : Rows := [2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1072]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 2, 1, 3, 4, 6, 7, 8, 5, 10, 9, 11]⟩, 334⟩, #v[0, 2, 1, 3, 4, 8, 5, 6, 7, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 2, 1, 3, 6, 4, 7, 8, 5, 10, 9, 11]⟩, 334⟩, #v[0, 2, 1, 3, 5, 8, 4, 6, 7, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 2, 1, 3, 6, 7, 4, 8, 5, 10, 9, 11]⟩, 334⟩, #v[0, 2, 1, 3, 6, 8, 4, 5, 7, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 2, 1, 3, 6, 7, 8, 4, 5, 10, 9, 11]⟩, 334⟩, #v[0, 2, 1, 3, 7, 8, 4, 5, 6, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[334]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 334) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 334) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 334) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 334) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 142) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 46) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 46) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 334 := by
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

end Chunk0357

namespace Chunk0358

def targetRow : Rows := [2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1136]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 335⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 335⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 335⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[0, 2, 1, 3, 4, 7, 5, 6, 8, 10, 9, 11]⟩, 335⟩, #v[0, 2, 1, 3, 4, 6, 7, 5, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 2, 1, 3, 7, 4, 5, 6, 8, 10, 9, 11]⟩, 335⟩, #v[0, 2, 1, 3, 5, 6, 7, 4, 8, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 2, 1, 3, 4, 5, 7, 8, 6, 10, 9, 11]⟩, 335⟩, #v[0, 2, 1, 3, 4, 5, 8, 6, 7, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[0, 2, 1, 3, 4, 7, 5, 8, 6, 10, 9, 11]⟩, 335⟩, #v[0, 2, 1, 3, 4, 6, 8, 5, 7, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[335]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 335) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 335) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 335) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 335) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 143) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 47) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 47) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 335 := by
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

end Chunk0358

namespace Chunk0359

def targetRow : Rows := [2032, 1008, 3568, 1536, 0, 0, 0, 0, 0, 0, 0, 1136]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 2, 1, 3, 7, 4, 5, 8, 6, 10, 9, 11]⟩, 335⟩, #v[0, 2, 1, 3, 5, 6, 8, 4, 7, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[0, 2, 1, 3, 4, 7, 8, 5, 6, 10, 9, 11]⟩, 335⟩, #v[0, 2, 1, 3, 4, 7, 8, 5, 6, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 2, 1, 3, 7, 4, 8, 5, 6, 10, 9, 11]⟩, 335⟩, #v[0, 2, 1, 3, 5, 7, 8, 4, 6, 10, 9, 11]), (⟨[2032, 3056, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 2, 1, 3, 7, 8, 4, 5, 6, 10, 9, 11]⟩, 335⟩, #v[0, 2, 1, 3, 6, 7, 8, 4, 5, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[335]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 335) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 335) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 335) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 335) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexRight modelSplit06_09Length (i := 143) (by decide)]
  unfold modelSplit09_13
  rw [modelIndexLeft modelSplit09_11Length (i := 47) (by decide)]
  unfold modelSplit09_11
  rw [modelIndexRight modelLeaf09Length (i := 47) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 335 := by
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

end Chunk0359

#print axioms Chunk0336.target_located
#print axioms Chunk0336.route_verified
#print axioms Chunk0337.target_located
#print axioms Chunk0337.route_verified
#print axioms Chunk0338.target_located
#print axioms Chunk0338.route_verified
#print axioms Chunk0339.target_located
#print axioms Chunk0339.route_verified
#print axioms Chunk0340.target_located
#print axioms Chunk0340.route_verified
#print axioms Chunk0341.target_located
#print axioms Chunk0341.route_verified
#print axioms Chunk0342.target_located
#print axioms Chunk0342.route_verified
#print axioms Chunk0343.target_located
#print axioms Chunk0343.route_verified
#print axioms Chunk0344.target_located
#print axioms Chunk0344.route_verified
#print axioms Chunk0345.target_located
#print axioms Chunk0345.route_verified
#print axioms Chunk0346.target_located
#print axioms Chunk0346.route_verified
#print axioms Chunk0347.target_located
#print axioms Chunk0347.route_verified
#print axioms Chunk0348.target_located
#print axioms Chunk0348.route_verified
#print axioms Chunk0349.target_located
#print axioms Chunk0349.route_verified
#print axioms Chunk0350.target_located
#print axioms Chunk0350.route_verified
#print axioms Chunk0351.target_located
#print axioms Chunk0351.route_verified
#print axioms Chunk0352.target_located
#print axioms Chunk0352.route_verified
#print axioms Chunk0353.target_located
#print axioms Chunk0353.route_verified
#print axioms Chunk0354.target_located
#print axioms Chunk0354.route_verified
#print axioms Chunk0355.target_located
#print axioms Chunk0355.route_verified
#print axioms Chunk0356.target_located
#print axioms Chunk0356.route_verified
#print axioms Chunk0357.target_located
#print axioms Chunk0357.route_verified
#print axioms Chunk0358.target_located
#print axioms Chunk0358.route_verified
#print axioms Chunk0359.target_located
#print axioms Chunk0359.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
