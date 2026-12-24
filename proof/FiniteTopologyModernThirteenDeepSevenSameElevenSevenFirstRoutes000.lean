module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0000

def targetRow : Rows := [1008, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 0⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 0⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 0⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1008, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 3, 2, 6, 7, 5, 4, 8, 9, 10, 11]⟩, 0⟩, #v[0, 1, 3, 2, 7, 6, 4, 5, 8, 9, 10, 11]), (⟨[1008, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 0⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[1008, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 5, 4, 10, 11]⟩, 0⟩, #v[0, 2, 3, 1, 9, 8, 4, 5, 6, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[0]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 0) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 0) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 0) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 0) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 0) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexLeft modelLeaf00Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 0 := by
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

end Chunk0000

namespace Chunk0001

def targetRow : Rows := [1008, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1009]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1009], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3056, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1008], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 1⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 1) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 1) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 1) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 1) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexLeft modelLeaf00Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1 := by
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

end Chunk0001

namespace Chunk0002

def targetRow : Rows := [1008, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 2) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 2) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 2) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 2) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 2) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexLeft modelLeaf00Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2 := by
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

end Chunk0002

namespace Chunk0003

def targetRow : Rows := [1008, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1266]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1266], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1844], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 3⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[1008, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1992], ⟨#v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 3⟩, #v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[0, 2, 3, 11, 8, 9, 4, 5, 6, 7, 10, 1]⟩, 3⟩, #v[0, 11, 1, 2, 6, 7, 8, 9, 4, 5, 10, 3]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[0, 2, 11, 3, 4, 5, 8, 9, 6, 7, 10, 1]⟩, 3⟩, #v[0, 11, 1, 3, 4, 5, 8, 9, 6, 7, 10, 2]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]⟩, 3⟩, #v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 3) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 3) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 3) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 3) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 3) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexLeft modelLeaf00Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3 := by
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

end Chunk0003

namespace Chunk0004

def targetRow : Rows := [1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 4⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 4⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 4⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[4]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 4) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 4) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 4) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 4) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 4) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexLeft modelLeaf00Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 4 := by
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

end Chunk0004

namespace Chunk0005

def targetRow : Rows := [1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 5⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 5⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 5⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 7, 6, 10, 11]⟩, 5⟩, #v[0, 2, 1, 3, 4, 5, 9, 8, 6, 7, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 5⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 3, 2, 7, 6, 4, 5, 8, 9, 10, 11]⟩, 5⟩, #v[0, 1, 3, 2, 6, 7, 5, 4, 8, 9, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 5⟩, #v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 2, 3, 1, 8, 9, 4, 5, 7, 6, 10, 11]⟩, 5⟩, #v[0, 3, 1, 2, 6, 7, 9, 8, 4, 5, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 5⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 3, 1, 2, 7, 6, 8, 9, 4, 5, 10, 11]⟩, 5⟩, #v[0, 2, 3, 1, 8, 9, 5, 4, 6, 7, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 3, 2, 1, 8, 9, 6, 7, 4, 5, 10, 11]⟩, 5⟩, #v[0, 3, 2, 1, 8, 9, 6, 7, 4, 5, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 3, 2, 1, 8, 9, 7, 6, 4, 5, 10, 11]⟩, 5⟩, #v[0, 3, 2, 1, 8, 9, 7, 6, 4, 5, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[5]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 5) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 5) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 5) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 5) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 5) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexLeft modelLeaf00Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 5 := by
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

end Chunk0005

namespace Chunk0006

def targetRow : Rows := [1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 192]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 6⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 6⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 6⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 6⟩, #v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 6⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 3, 2, 1, 8, 9, 6, 7, 4, 5, 10, 11]⟩, 6⟩, #v[0, 3, 2, 1, 8, 9, 6, 7, 4, 5, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[6]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 6) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 6) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 6) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 6) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 6) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexLeft modelLeaf00Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 6 := by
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

end Chunk0006

namespace Chunk0007

def targetRow : Rows := [1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 320]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 7⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 7⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 7⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 7⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 7⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 1, 3, 2, 7, 6, 4, 5, 8, 9, 10, 11]⟩, 7⟩, #v[0, 1, 3, 2, 6, 7, 5, 4, 8, 9, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 7⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 1, 3, 2, 7, 6, 4, 5, 9, 8, 10, 11]⟩, 7⟩, #v[0, 1, 3, 2, 6, 7, 5, 4, 9, 8, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 7⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 3, 1, 2, 7, 6, 8, 9, 4, 5, 10, 11]⟩, 7⟩, #v[0, 2, 3, 1, 8, 9, 5, 4, 6, 7, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 3, 1, 2, 6, 7, 9, 8, 4, 5, 10, 11]⟩, 7⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 7, 6, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 3, 1, 2, 7, 6, 9, 8, 4, 5, 10, 11]⟩, 7⟩, #v[0, 2, 3, 1, 8, 9, 5, 4, 7, 6, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[7]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 7) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 7) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 7) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 7) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 7) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexLeft modelLeaf00Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 7 := by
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

end Chunk0007

namespace Chunk0008

def targetRow : Rows := [1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 448]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 8⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 8⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 8⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 2, 1, 3, 4, 5, 9, 8, 6, 7, 10, 11]⟩, 8⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 7, 6, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 8⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 8⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 8⟩, #v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 2, 3, 1, 9, 8, 4, 5, 6, 7, 10, 11]⟩, 8⟩, #v[0, 3, 1, 2, 6, 7, 8, 9, 5, 4, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 8⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 3, 1, 2, 6, 7, 9, 8, 4, 5, 10, 11]⟩, 8⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 7, 6, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[0, 3, 2, 1, 8, 9, 6, 7, 4, 5, 10, 11]⟩, 8⟩, #v[0, 3, 2, 1, 8, 9, 6, 7, 4, 5, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 3, 2, 1, 9, 8, 6, 7, 4, 5, 10, 11]⟩, 8⟩, #v[0, 3, 2, 1, 8, 9, 6, 7, 5, 4, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[8]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 8) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 8) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 8) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 8) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 8) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexLeft modelLeaf00Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 8 := by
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

end Chunk0008

namespace Chunk0009

def targetRow : Rows := [1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 960]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 9⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 9⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 9⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[9]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 9) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 9) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 9) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 9) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 9) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexLeft modelLeaf00Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 9 := by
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

end Chunk0009

namespace Chunk0010

def targetRow : Rows := [1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 10⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 10⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 10⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[10]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 10) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 10) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 10) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 10) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 10) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexLeft modelLeaf00Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 10 := by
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

end Chunk0010

namespace Chunk0011

def targetRow : Rows := [1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1088]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 11⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 11⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 11⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 7, 6, 10, 11]⟩, 11⟩, #v[0, 2, 1, 3, 4, 5, 9, 8, 6, 7, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 11⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 1, 3, 2, 7, 6, 4, 5, 8, 9, 10, 11]⟩, 11⟩, #v[0, 1, 3, 2, 6, 7, 5, 4, 8, 9, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 11⟩, #v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 2, 3, 1, 8, 9, 4, 5, 7, 6, 10, 11]⟩, 11⟩, #v[0, 3, 1, 2, 6, 7, 9, 8, 4, 5, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 11⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 3, 1, 2, 7, 6, 8, 9, 4, 5, 10, 11]⟩, 11⟩, #v[0, 2, 3, 1, 8, 9, 5, 4, 6, 7, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 3, 2, 1, 8, 9, 6, 7, 4, 5, 10, 11]⟩, 11⟩, #v[0, 3, 2, 1, 8, 9, 6, 7, 4, 5, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 3, 2, 1, 8, 9, 7, 6, 4, 5, 10, 11]⟩, 11⟩, #v[0, 3, 2, 1, 8, 9, 7, 6, 4, 5, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[11]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 11) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 11) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 11) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 11) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 11) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexLeft modelLeaf00Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 11 := by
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

end Chunk0011

namespace Chunk0012

def targetRow : Rows := [1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1216]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 12⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 12⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 12⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 12⟩, #v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 12⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 3, 2, 1, 8, 9, 6, 7, 4, 5, 10, 11]⟩, 12⟩, #v[0, 3, 2, 1, 8, 9, 6, 7, 4, 5, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[12]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 12) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 12) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 12) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 12) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 12) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexLeft modelLeaf00Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 12 := by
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

end Chunk0012

namespace Chunk0013

def targetRow : Rows := [1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1344]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 13⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 13⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 13⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 13⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 13⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 1, 3, 2, 7, 6, 4, 5, 8, 9, 10, 11]⟩, 13⟩, #v[0, 1, 3, 2, 6, 7, 5, 4, 8, 9, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 13⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 3, 2, 7, 6, 4, 5, 9, 8, 10, 11]⟩, 13⟩, #v[0, 1, 3, 2, 6, 7, 5, 4, 9, 8, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 13⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[0, 3, 1, 2, 7, 6, 8, 9, 4, 5, 10, 11]⟩, 13⟩, #v[0, 2, 3, 1, 8, 9, 5, 4, 6, 7, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[0, 3, 1, 2, 6, 7, 9, 8, 4, 5, 10, 11]⟩, 13⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 7, 6, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 3, 1, 2, 7, 6, 9, 8, 4, 5, 10, 11]⟩, 13⟩, #v[0, 2, 3, 1, 8, 9, 5, 4, 7, 6, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[13]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 13) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 13) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 13) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 13) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 13) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexLeft modelLeaf00Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 13 := by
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

end Chunk0013

namespace Chunk0014

def targetRow : Rows := [1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1472]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 14⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 14⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 14⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[1008, 1264, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 2, 1, 3, 4, 5, 9, 8, 6, 7, 10, 11]⟩, 14⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 7, 6, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 14⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 14⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 14⟩, #v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[1008, 1264, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 2, 3, 1, 9, 8, 4, 5, 6, 7, 10, 11]⟩, 14⟩, #v[0, 3, 1, 2, 6, 7, 8, 9, 5, 4, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]⟩, 14⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[0, 3, 1, 2, 6, 7, 9, 8, 4, 5, 10, 11]⟩, 14⟩, #v[0, 2, 3, 1, 8, 9, 4, 5, 7, 6, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[0, 3, 2, 1, 8, 9, 6, 7, 4, 5, 10, 11]⟩, 14⟩, #v[0, 3, 2, 1, 8, 9, 6, 7, 4, 5, 10, 11]), (⟨[1008, 3312, 1840, 1984, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 3, 2, 1, 9, 8, 6, 7, 4, 5, 10, 11]⟩, 14⟩, #v[0, 3, 2, 1, 8, 9, 6, 7, 5, 4, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[14]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 14) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 14) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 14) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 14) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 14) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexLeft modelLeaf00Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 14 := by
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

end Chunk0014

namespace Chunk0015

def targetRow : Rows := [1008, 1264, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1264, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 15⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1264, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 15⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1008, 3312, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 15⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[1008, 3312, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 2, 1, 3, 4, 5, 9, 8, 6, 7, 10, 11]⟩, 15⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 7, 6, 10, 11]), (⟨[1008, 3312, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 15⟩, #v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11]), (⟨[1008, 3312, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 2, 3, 1, 9, 8, 4, 5, 6, 7, 10, 11]⟩, 15⟩, #v[0, 3, 1, 2, 6, 7, 8, 9, 5, 4, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[15]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 15) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 15) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 15) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 15) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 15) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexLeft modelLeaf00Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 15 := by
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

end Chunk0015

namespace Chunk0016

def targetRow : Rows := [1008, 1264, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1264, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 16⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 3312, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 16⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[1008, 3312, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 2, 3, 1, 8, 9, 4, 5, 6, 7, 10, 11]⟩, 16⟩, #v[0, 3, 1, 2, 6, 7, 8, 9, 4, 5, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[16]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 16) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 16) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 16) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 16) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 16) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexLeft modelLeaf00Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 16 := by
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

end Chunk0016

namespace Chunk0017

def targetRow : Rows := [1008, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 17⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 17⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 17⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[17]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 17) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 17) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 17) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 17) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 17) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexLeft modelLeaf00Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 17 := by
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

end Chunk0017

namespace Chunk0018

def targetRow : Rows := [1008, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 18⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 18⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[18]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 18) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 18) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 18) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 18) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 18) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexLeft modelLeaf00Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 18 := by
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

end Chunk0018

namespace Chunk0019

def targetRow : Rows := [1008, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 19⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 19⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[19]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 19) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 19) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 19) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 19) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 19) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexLeft modelLeaf00Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 19 := by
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

end Chunk0019

namespace Chunk0020

def targetRow : Rows := [1008, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 1009]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 1009], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 20⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 1522], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 20⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[1008, 3568, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 1520], ⟨#v[1, 11, 2, 3, 4, 5, 6, 7, 8, 10, 9, 0]⟩, 20⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 1]), (⟨[3056, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 1008], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 20⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[20]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 20) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 20) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 20) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 20) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 20) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexLeft modelLeaf00Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 20 := by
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

end Chunk0020

namespace Chunk0021

def targetRow : Rows := [1008, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 1652]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 1652], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 21⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3696, 1920, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 21⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[21]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 21) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 21) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 21) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 21) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 21) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexLeft modelLeaf00Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 21 := by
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

end Chunk0021

namespace Chunk0022

def targetRow : Rows := [1008, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 1928]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 1928], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 22⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 1648, 3968, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 10, 3]⟩, 22⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 10, 3])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[22]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 22) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 22) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 22) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 22) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 22) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexLeft modelLeaf00Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 22 := by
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

end Chunk0022

namespace Chunk0023

def targetRow : Rows := [1008, 1520, 1648, 3968, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1520, 1648, 3968, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 23⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[23]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 23) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 23) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 23) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 23) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 23) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexLeft modelLeaf00Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 23 := by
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

end Chunk0023

#print axioms Chunk0000.target_located
#print axioms Chunk0000.route_verified
#print axioms Chunk0001.target_located
#print axioms Chunk0001.route_verified
#print axioms Chunk0002.target_located
#print axioms Chunk0002.route_verified
#print axioms Chunk0003.target_located
#print axioms Chunk0003.route_verified
#print axioms Chunk0004.target_located
#print axioms Chunk0004.route_verified
#print axioms Chunk0005.target_located
#print axioms Chunk0005.route_verified
#print axioms Chunk0006.target_located
#print axioms Chunk0006.route_verified
#print axioms Chunk0007.target_located
#print axioms Chunk0007.route_verified
#print axioms Chunk0008.target_located
#print axioms Chunk0008.route_verified
#print axioms Chunk0009.target_located
#print axioms Chunk0009.route_verified
#print axioms Chunk0010.target_located
#print axioms Chunk0010.route_verified
#print axioms Chunk0011.target_located
#print axioms Chunk0011.route_verified
#print axioms Chunk0012.target_located
#print axioms Chunk0012.route_verified
#print axioms Chunk0013.target_located
#print axioms Chunk0013.route_verified
#print axioms Chunk0014.target_located
#print axioms Chunk0014.route_verified
#print axioms Chunk0015.target_located
#print axioms Chunk0015.route_verified
#print axioms Chunk0016.target_located
#print axioms Chunk0016.route_verified
#print axioms Chunk0017.target_located
#print axioms Chunk0017.route_verified
#print axioms Chunk0018.target_located
#print axioms Chunk0018.route_verified
#print axioms Chunk0019.target_located
#print axioms Chunk0019.route_verified
#print axioms Chunk0020.target_located
#print axioms Chunk0020.route_verified
#print axioms Chunk0021.target_located
#print axioms Chunk0021.route_verified
#print axioms Chunk0022.target_located
#print axioms Chunk0022.route_verified
#print axioms Chunk0023.target_located
#print axioms Chunk0023.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
