module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0528

def targetRow : Rows := [2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 504⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 504⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[504]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 504) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 504) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 504) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 88) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexLeft modelSplit13_16Length (i := 88) (by decide)]
  unfold modelSplit13_16
  rw [modelIndexRight modelLeaf13Length (i := 88) (by decide)]
  unfold modelSplit14_16
  rw [modelIndexRight modelLeaf14Length (i := 56) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 504 := by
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

end Chunk0528

namespace Chunk0529

def targetRow : Rows := [2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 505⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 505⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 505⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 505⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[505]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 505) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 505) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 505) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 89) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexLeft modelSplit13_16Length (i := 89) (by decide)]
  unfold modelSplit13_16
  rw [modelIndexRight modelLeaf13Length (i := 89) (by decide)]
  unfold modelSplit14_16
  rw [modelIndexRight modelLeaf14Length (i := 57) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 505 := by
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

end Chunk0529

namespace Chunk0530

def targetRow : Rows := [2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 506⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 506⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[506]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 506) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 506) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 506) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 90) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexLeft modelSplit13_16Length (i := 90) (by decide)]
  unfold modelSplit13_16
  rw [modelIndexRight modelLeaf13Length (i := 90) (by decide)]
  unfold modelSplit14_16
  rw [modelIndexRight modelLeaf14Length (i := 58) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 506 := by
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

end Chunk0530

namespace Chunk0531

def targetRow : Rows := [2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 507⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 507⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[507]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 507) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 507) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 507) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 91) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexLeft modelSplit13_16Length (i := 91) (by decide)]
  unfold modelSplit13_16
  rw [modelIndexRight modelLeaf13Length (i := 91) (by decide)]
  unfold modelSplit14_16
  rw [modelIndexRight modelLeaf14Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 507 := by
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

end Chunk0531

namespace Chunk0532

def targetRow : Rows := [2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 144]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 508⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 508⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 508⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 508⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[508]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 508) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 508) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 508) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 92) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexLeft modelSplit13_16Length (i := 92) (by decide)]
  unfold modelSplit13_16
  rw [modelIndexRight modelLeaf13Length (i := 92) (by decide)]
  unfold modelSplit14_16
  rw [modelIndexRight modelLeaf14Length (i := 60) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 508 := by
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

end Chunk0532

namespace Chunk0533

def targetRow : Rows := [2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 176]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 509⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 509⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[509]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 509) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 509) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 509) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 93) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexLeft modelSplit13_16Length (i := 93) (by decide)]
  unfold modelSplit13_16
  rw [modelIndexRight modelLeaf13Length (i := 93) (by decide)]
  unfold modelSplit14_16
  rw [modelIndexRight modelLeaf14Length (i := 61) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 509 := by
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

end Chunk0533

namespace Chunk0534

def targetRow : Rows := [2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 510⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 510⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 510⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 510⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 510⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 9, 10, 8, 11]⟩, 510⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[510]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 510) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 510) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 510) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 94) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexLeft modelSplit13_16Length (i := 94) (by decide)]
  unfold modelSplit13_16
  rw [modelIndexRight modelLeaf13Length (i := 94) (by decide)]
  unfold modelSplit14_16
  rw [modelIndexRight modelLeaf14Length (i := 62) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 510 := by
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

end Chunk0534

namespace Chunk0535

def targetRow : Rows := [2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 272]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 511⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 511⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 511⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 511⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 511⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 511⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 511⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 511⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 511⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 9, 8, 10, 11]⟩, 511⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 9, 8, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 9, 10, 8, 11]⟩, 511⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 10, 8, 9, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 9, 10, 8, 11]⟩, 511⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[511]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 511) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 511) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 511) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 95) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexLeft modelSplit13_16Length (i := 95) (by decide)]
  unfold modelSplit13_16
  rw [modelIndexRight modelLeaf13Length (i := 95) (by decide)]
  unfold modelSplit14_16
  rw [modelIndexRight modelLeaf14Length (i := 63) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 511 := by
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

end Chunk0535

namespace Chunk0536

def targetRow : Rows := [2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 304]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 512⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 512⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 512⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 512⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 512⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 9, 10, 8, 11]⟩, 512⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[512]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 512) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 512) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 512) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 96) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 96) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 512 := by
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

end Chunk0536

namespace Chunk0537

def targetRow : Rows := [2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 384]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 513⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 513⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 513⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 513⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 513⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 9, 10, 8, 11]⟩, 513⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[513]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 513) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 513) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 513) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 97) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 97) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 513 := by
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

end Chunk0537

namespace Chunk0538

def targetRow : Rows := [2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 400]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 514⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 514⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 514⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 514⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 514⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 514⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 514⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 514⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 514⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 9, 8, 10, 11]⟩, 514⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 9, 8, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 9, 10, 8, 11]⟩, 514⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 10, 8, 9, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 9, 10, 8, 11]⟩, 514⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[514]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 514) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 514) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 514) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 98) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 98) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 514 := by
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

end Chunk0538

namespace Chunk0539

def targetRow : Rows := [2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 432]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 515⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 515⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 515⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 515⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 515⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 9, 10, 8, 11]⟩, 515⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[515]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 515) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 515) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 515) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 99) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 99) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 515 := by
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

end Chunk0539

namespace Chunk0540

def targetRow : Rows := [2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 768]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 516⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 516⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 516⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 516⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 516⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 10, 8, 9, 11]⟩, 516⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[516]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 516) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 516) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 516) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 100) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 100) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 516 := by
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

end Chunk0540

namespace Chunk0541

def targetRow : Rows := [2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 784]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 517⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 517⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 517⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 517⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 517⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 517⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 517⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 517⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 517⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 10, 9, 11]⟩, 517⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 10, 9, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 10, 8, 9, 11]⟩, 517⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 9, 10, 8, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 10, 8, 9, 11]⟩, 517⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[517]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 517) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 517) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 517) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 101) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 101) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 517 := by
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

end Chunk0541

namespace Chunk0542

def targetRow : Rows := [2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 816]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 518⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 518⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 518⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 518⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 518⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 10, 8, 9, 11]⟩, 518⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[518]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 518) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 518) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 518) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 102) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 102) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 518 := by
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

end Chunk0542

namespace Chunk0543

def targetRow : Rows := [2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 896]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 519⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 519⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 519⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 519⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 519⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 10, 8, 9, 11]⟩, 519⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[519]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 519) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 519) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 519) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 103) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 103) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 519 := by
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

end Chunk0543

namespace Chunk0544

def targetRow : Rows := [2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 912]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 520⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 520⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 520⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 520⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 520⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 520⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 520⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 520⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 520⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 10, 9, 11]⟩, 520⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 10, 9, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 10, 8, 9, 11]⟩, 520⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 9, 10, 8, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 10, 8, 9, 11]⟩, 520⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[520]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 520) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 520) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 520) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 104) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 104) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 520 := by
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

end Chunk0544

namespace Chunk0545

def targetRow : Rows := [2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 944]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 521⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 521⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 521⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 521⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 521⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 10, 8, 9, 11]⟩, 521⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[521]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 521) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 521) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 521) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 105) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 105) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 521 := by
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

end Chunk0545

namespace Chunk0546

def targetRow : Rows := [2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1792]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 522⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 522⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[522]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 522) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 522) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 522) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 106) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 106) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 522 := by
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

end Chunk0546

namespace Chunk0547

def targetRow : Rows := [2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1808]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 523⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 523⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 523⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 523⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[523]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 523) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 523) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 523) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 107) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 107) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 523 := by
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

end Chunk0547

namespace Chunk0548

def targetRow : Rows := [2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1840]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 524⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 524⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[524]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 524) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 524) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 524) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 108) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 108) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 524 := by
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

end Chunk0548

namespace Chunk0549

def targetRow : Rows := [2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1920]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 525⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 525⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[525]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 525) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 525) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 525) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 109) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 109) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 525 := by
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

end Chunk0549

namespace Chunk0550

def targetRow : Rows := [2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1936]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1936], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 526⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 526⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 526⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 526⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[526]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 526) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 526) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 526) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 110) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 110) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 526 := by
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

end Chunk0550

namespace Chunk0551

def targetRow : Rows := [2032, 1904, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1904, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 527⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 527⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[527]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 527) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 527) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 527) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 111) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 111) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 527 := by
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

end Chunk0551

#print axioms Chunk0528.target_located
#print axioms Chunk0528.route_verified
#print axioms Chunk0529.target_located
#print axioms Chunk0529.route_verified
#print axioms Chunk0530.target_located
#print axioms Chunk0530.route_verified
#print axioms Chunk0531.target_located
#print axioms Chunk0531.route_verified
#print axioms Chunk0532.target_located
#print axioms Chunk0532.route_verified
#print axioms Chunk0533.target_located
#print axioms Chunk0533.route_verified
#print axioms Chunk0534.target_located
#print axioms Chunk0534.route_verified
#print axioms Chunk0535.target_located
#print axioms Chunk0535.route_verified
#print axioms Chunk0536.target_located
#print axioms Chunk0536.route_verified
#print axioms Chunk0537.target_located
#print axioms Chunk0537.route_verified
#print axioms Chunk0538.target_located
#print axioms Chunk0538.route_verified
#print axioms Chunk0539.target_located
#print axioms Chunk0539.route_verified
#print axioms Chunk0540.target_located
#print axioms Chunk0540.route_verified
#print axioms Chunk0541.target_located
#print axioms Chunk0541.route_verified
#print axioms Chunk0542.target_located
#print axioms Chunk0542.route_verified
#print axioms Chunk0543.target_located
#print axioms Chunk0543.route_verified
#print axioms Chunk0544.target_located
#print axioms Chunk0544.route_verified
#print axioms Chunk0545.target_located
#print axioms Chunk0545.route_verified
#print axioms Chunk0546.target_located
#print axioms Chunk0546.route_verified
#print axioms Chunk0547.target_located
#print axioms Chunk0547.route_verified
#print axioms Chunk0548.target_located
#print axioms Chunk0548.route_verified
#print axioms Chunk0549.target_located
#print axioms Chunk0549.route_verified
#print axioms Chunk0550.target_located
#print axioms Chunk0550.route_verified
#print axioms Chunk0551.target_located
#print axioms Chunk0551.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
