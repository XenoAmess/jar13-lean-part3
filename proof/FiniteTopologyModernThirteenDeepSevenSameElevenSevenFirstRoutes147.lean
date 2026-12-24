module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk3528

def targetRow : Rows := [4080, 4080, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3213⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 3213⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 4080, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 3213⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 4080, 4064, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 3213⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3213]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3213) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1549) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 717) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 301) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexRight modelSplit97_100Length (i := 109) (by decide)]
  unfold modelSplit100_104
  rw [modelIndexLeft modelSplit100_102Length (i := 13) (by decide)]
  unfold modelSplit100_102
  rw [modelIndexLeft modelLeaf100Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3213 := by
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

end Chunk3528

namespace Chunk3529

def targetRow : Rows := [4080, 4080, 4064, 1984, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 4064, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3214⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4064, 1984, 0, 2048, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 5]⟩, 3214⟩, #v[0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 5])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3214]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3214) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1550) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 718) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 302) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexRight modelSplit97_100Length (i := 110) (by decide)]
  unfold modelSplit100_104
  rw [modelIndexLeft modelSplit100_102Length (i := 14) (by decide)]
  unfold modelSplit100_102
  rw [modelIndexLeft modelLeaf100Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3214 := by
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

end Chunk3529

namespace Chunk3530

def targetRow : Rows := [4080, 4080, 4064, 1984, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 4064, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3215⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4064, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 3215⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 4064, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 3215⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4080, 4080, 4064, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 3215⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[4080, 4080, 4064, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 3215⟩, #v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3215]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3215) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1551) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 719) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 303) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexRight modelSplit97_100Length (i := 111) (by decide)]
  unfold modelSplit100_104
  rw [modelIndexLeft modelSplit100_102Length (i := 15) (by decide)]
  unfold modelSplit100_102
  rw [modelIndexLeft modelLeaf100Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3215 := by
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

end Chunk3530

namespace Chunk3531

def targetRow : Rows := [4080, 4080, 4064, 3584, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 4064, 3584, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3216⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4064, 3584, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 3216⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 4080, 4064, 3584, 0, 0, 0, 0, 0, 0, 2048, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 9]⟩, 3216⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10]), (⟨[4080, 4080, 4064, 3584, 0, 0, 0, 0, 0, 2048, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 10, 9]⟩, 3216⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 10, 9])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3216]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3216) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1552) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 720) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 304) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexRight modelSplit97_100Length (i := 112) (by decide)]
  unfold modelSplit100_104
  rw [modelIndexLeft modelSplit100_102Length (i := 16) (by decide)]
  unfold modelSplit100_102
  rw [modelIndexLeft modelLeaf100Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3216 := by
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

end Chunk3531

namespace Chunk3532

def targetRow : Rows := [4080, 4080, 4064, 3840, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 4064, 3840, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3217⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4064, 3840, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 3217⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 4080, 4064, 3840, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 3217⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 4080, 4064, 3840, 0, 0, 0, 0, 0, 0, 2048, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 8]⟩, 3217⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10]), (⟨[4080, 4080, 4064, 3840, 0, 0, 0, 0, 0, 2048, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 10, 8]⟩, 3217⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 11, 8, 10, 9]), (⟨[4080, 4080, 4064, 3840, 0, 0, 0, 0, 2048, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10, 8]⟩, 3217⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10, 8])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3217]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3217) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1553) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 721) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 305) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexRight modelSplit97_100Length (i := 113) (by decide)]
  unfold modelSplit100_104
  rw [modelIndexLeft modelSplit100_102Length (i := 17) (by decide)]
  unfold modelSplit100_102
  rw [modelIndexLeft modelLeaf100Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3217 := by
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

end Chunk3532

namespace Chunk3533

def targetRow : Rows := [4080, 4080, 4064, 3968, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 4064, 3968, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3218⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4064, 3968, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 3218⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 4080, 4064, 3968, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 3218⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 4080, 4064, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 3218⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 4080, 4064, 3968, 0, 0, 0, 0, 0, 0, 2048, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 7]⟩, 3218⟩, #v[0, 1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10]), (⟨[4080, 4080, 4064, 3968, 0, 0, 0, 0, 0, 2048, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 10, 7]⟩, 3218⟩, #v[0, 1, 2, 3, 4, 5, 6, 11, 7, 8, 10, 9]), (⟨[4080, 4080, 4064, 3968, 0, 0, 0, 0, 2048, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 11, 9, 10, 7]⟩, 3218⟩, #v[0, 1, 2, 3, 4, 5, 6, 11, 7, 9, 10, 8]), (⟨[4080, 4080, 4064, 3968, 0, 0, 0, 2048, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 7]⟩, 3218⟩, #v[0, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 7])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3218]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3218) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1554) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 722) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 306) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexRight modelSplit97_100Length (i := 114) (by decide)]
  unfold modelSplit100_104
  rw [modelIndexLeft modelSplit100_102Length (i := 18) (by decide)]
  unfold modelSplit100_102
  rw [modelIndexLeft modelLeaf100Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3218 := by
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

end Chunk3533

namespace Chunk3534

def targetRow : Rows := [4080, 4080, 4064, 4032, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 4064, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3219⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4064, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 3219⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 4064, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 3219⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4080, 4080, 4064, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 3219⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[4080, 4080, 4064, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 3219⟩, #v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]), (⟨[4080, 4080, 4064, 4032, 0, 0, 0, 0, 0, 0, 2048, 0], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 6]⟩, 3219⟩, #v[0, 1, 2, 3, 4, 5, 11, 6, 7, 8, 9, 10]), (⟨[4080, 4080, 4064, 4032, 0, 0, 0, 0, 0, 2048, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 10, 6]⟩, 3219⟩, #v[0, 1, 2, 3, 4, 5, 11, 6, 7, 8, 10, 9]), (⟨[4080, 4080, 4064, 4032, 0, 0, 0, 0, 2048, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 11, 9, 10, 6]⟩, 3219⟩, #v[0, 1, 2, 3, 4, 5, 11, 6, 7, 9, 10, 8]), (⟨[4080, 4080, 4064, 4032, 0, 0, 0, 2048, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 7, 11, 8, 9, 10, 6]⟩, 3219⟩, #v[0, 1, 2, 3, 4, 5, 11, 6, 8, 9, 10, 7]), (⟨[4080, 4080, 4064, 4032, 0, 0, 2048, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 11, 7, 8, 9, 10, 6]⟩, 3219⟩, #v[0, 1, 2, 3, 4, 5, 11, 7, 8, 9, 10, 6])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3219]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3219) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1555) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 723) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 307) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexRight modelSplit97_100Length (i := 115) (by decide)]
  unfold modelSplit100_104
  rw [modelIndexLeft modelSplit100_102Length (i := 19) (by decide)]
  unfold modelSplit100_102
  rw [modelIndexLeft modelLeaf100Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3219 := by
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

end Chunk3534

namespace Chunk3535

def targetRow : Rows := [4080, 4080, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3220⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 3220⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 3220⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 3220⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[4080, 4080, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 3220⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[4080, 4080, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5, 11]⟩, 3220⟩, #v[0, 1, 2, 3, 4, 10, 5, 6, 7, 8, 9, 11]), (⟨[4080, 4080, 4064, 4064, 0, 0, 0, 0, 0, 0, 2048, 0], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 5]⟩, 3220⟩, #v[0, 1, 2, 3, 4, 11, 5, 6, 7, 8, 9, 10]), (⟨[4080, 4080, 4064, 4064, 0, 0, 0, 0, 0, 2048, 0, 0], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 10, 5]⟩, 3220⟩, #v[0, 1, 2, 3, 4, 11, 5, 6, 7, 8, 10, 9]), (⟨[4080, 4080, 4064, 4064, 0, 0, 0, 0, 2048, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 11, 9, 10, 5]⟩, 3220⟩, #v[0, 1, 2, 3, 4, 11, 5, 6, 7, 9, 10, 8]), (⟨[4080, 4080, 4064, 4064, 0, 0, 0, 2048, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 6, 7, 11, 8, 9, 10, 5]⟩, 3220⟩, #v[0, 1, 2, 3, 4, 11, 5, 6, 8, 9, 10, 7]), (⟨[4080, 4080, 4064, 4064, 0, 0, 2048, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 6, 11, 7, 8, 9, 10, 5]⟩, 3220⟩, #v[0, 1, 2, 3, 4, 11, 5, 7, 8, 9, 10, 6]), (⟨[4080, 4080, 4064, 4064, 0, 2048, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 5]⟩, 3220⟩, #v[0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 5])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3220]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3220) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1556) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 724) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 308) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexRight modelSplit97_100Length (i := 116) (by decide)]
  unfold modelSplit100_104
  rw [modelIndexLeft modelSplit100_102Length (i := 20) (by decide)]
  unfold modelSplit100_102
  rw [modelIndexLeft modelLeaf100Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3220 := by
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

end Chunk3535

namespace Chunk3536

def targetRow : Rows := [4080, 4080, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3221⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 3221⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 3221⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 3221⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 3221⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[4080, 4080, 4080, 1536, 0, 0, 0, 0, 2048, 0, 0, 0], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 11, 9, 10, 4]⟩, 3221⟩, #v[0, 1, 2, 3, 11, 4, 5, 6, 7, 9, 10, 8]), (⟨[4080, 4080, 4080, 1536, 0, 0, 0, 2048, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 5, 6, 7, 11, 8, 9, 10, 4]⟩, 3221⟩, #v[0, 1, 2, 3, 11, 4, 5, 6, 8, 9, 10, 7]), (⟨[4080, 4080, 4080, 1536, 0, 0, 2048, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 5, 6, 11, 7, 8, 9, 10, 4]⟩, 3221⟩, #v[0, 1, 2, 3, 11, 4, 5, 7, 8, 9, 10, 6]), (⟨[4080, 4080, 4080, 1536, 0, 2048, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 5, 11, 6, 7, 8, 9, 10, 4]⟩, 3221⟩, #v[0, 1, 2, 3, 11, 4, 6, 7, 8, 9, 10, 5]), (⟨[4080, 4080, 4080, 1536, 2048, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4]⟩, 3221⟩, #v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3221]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3221) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1557) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 725) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 309) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexRight modelSplit97_100Length (i := 117) (by decide)]
  unfold modelSplit100_104
  rw [modelIndexLeft modelSplit100_102Length (i := 21) (by decide)]
  unfold modelSplit100_102
  rw [modelIndexLeft modelLeaf100Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3221 := by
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

end Chunk3536

namespace Chunk3537

def targetRow : Rows := [4080, 4080, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3222⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 3222⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3222]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3222) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1558) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 726) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 310) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexRight modelSplit97_100Length (i := 118) (by decide)]
  unfold modelSplit100_104
  rw [modelIndexLeft modelSplit100_102Length (i := 22) (by decide)]
  unfold modelSplit100_102
  rw [modelIndexLeft modelLeaf100Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3222 := by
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

end Chunk3537

namespace Chunk3538

def targetRow : Rows := [4080, 4080, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3223⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 3223⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 3223⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 3223⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 1792, 0, 0, 0, 2048, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 5, 6, 7, 11, 8, 9, 10, 4]⟩, 3223⟩, #v[0, 1, 2, 3, 11, 4, 5, 6, 8, 9, 10, 7]), (⟨[4080, 4080, 4080, 1792, 0, 0, 2048, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 5, 6, 11, 7, 8, 9, 10, 4]⟩, 3223⟩, #v[0, 1, 2, 3, 11, 4, 5, 7, 8, 9, 10, 6]), (⟨[4080, 4080, 4080, 1792, 0, 2048, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 5, 11, 6, 7, 8, 9, 10, 4]⟩, 3223⟩, #v[0, 1, 2, 3, 11, 4, 6, 7, 8, 9, 10, 5]), (⟨[4080, 4080, 4080, 1792, 2048, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4]⟩, 3223⟩, #v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3223]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3223) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1559) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 727) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 311) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexRight modelSplit97_100Length (i := 119) (by decide)]
  unfold modelSplit100_104
  rw [modelIndexLeft modelSplit100_102Length (i := 23) (by decide)]
  unfold modelSplit100_102
  rw [modelIndexLeft modelLeaf100Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3223 := by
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

end Chunk3538

namespace Chunk3539

def targetRow : Rows := [4080, 4080, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3224⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 3224⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 4080, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 3224⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3224]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3224) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1560) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 728) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 312) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexRight modelSplit97_100Length (i := 120) (by decide)]
  unfold modelSplit100_104
  rw [modelIndexLeft modelSplit100_102Length (i := 24) (by decide)]
  unfold modelSplit100_102
  rw [modelIndexLeft modelLeaf100Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3224 := by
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

end Chunk3539

namespace Chunk3540

def targetRow : Rows := [4080, 4080, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3225⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 3225⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 3225⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 1920, 0, 0, 2048, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 5, 6, 11, 7, 8, 9, 10, 4]⟩, 3225⟩, #v[0, 1, 2, 3, 11, 4, 5, 7, 8, 9, 10, 6]), (⟨[4080, 4080, 4080, 1920, 0, 2048, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 5, 11, 6, 7, 8, 9, 10, 4]⟩, 3225⟩, #v[0, 1, 2, 3, 11, 4, 6, 7, 8, 9, 10, 5]), (⟨[4080, 4080, 4080, 1920, 2048, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4]⟩, 3225⟩, #v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3225]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3225) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1561) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 729) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 313) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexRight modelSplit97_100Length (i := 121) (by decide)]
  unfold modelSplit100_104
  rw [modelIndexLeft modelSplit100_102Length (i := 25) (by decide)]
  unfold modelSplit100_102
  rw [modelIndexLeft modelLeaf100Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3225 := by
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

end Chunk3540

namespace Chunk3541

def targetRow : Rows := [4080, 4080, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3226⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 3226⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 4080, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 3226⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 4080, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 3226⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3226]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3226) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1562) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 730) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 314) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexRight modelSplit97_100Length (i := 122) (by decide)]
  unfold modelSplit100_104
  rw [modelIndexLeft modelSplit100_102Length (i := 26) (by decide)]
  unfold modelSplit100_102
  rw [modelIndexLeft modelLeaf100Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3226 := by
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

end Chunk3541

namespace Chunk3542

def targetRow : Rows := [4080, 4080, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3227⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 3227⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 1984, 0, 2048, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 5, 11, 6, 7, 8, 9, 10, 4]⟩, 3227⟩, #v[0, 1, 2, 3, 11, 4, 6, 7, 8, 9, 10, 5]), (⟨[4080, 4080, 4080, 1984, 2048, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4]⟩, 3227⟩, #v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3227]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3227) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1563) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 731) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 315) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexRight modelSplit97_100Length (i := 123) (by decide)]
  unfold modelSplit100_104
  rw [modelIndexLeft modelSplit100_102Length (i := 27) (by decide)]
  unfold modelSplit100_102
  rw [modelIndexLeft modelLeaf100Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3227 := by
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

end Chunk3542

namespace Chunk3543

def targetRow : Rows := [4080, 4080, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3228⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 3228⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 3228⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4080, 4080, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 3228⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[4080, 4080, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 3228⟩, #v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3228]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3228) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1564) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 732) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 316) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexRight modelSplit97_100Length (i := 124) (by decide)]
  unfold modelSplit100_104
  rw [modelIndexLeft modelSplit100_102Length (i := 28) (by decide)]
  unfold modelSplit100_102
  rw [modelIndexLeft modelLeaf100Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3228 := by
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

end Chunk3543

namespace Chunk3544

def targetRow : Rows := [4080, 4080, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3229⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 2016, 2048, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4]⟩, 3229⟩, #v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3229]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3229) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1565) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 733) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 317) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexRight modelSplit97_100Length (i := 125) (by decide)]
  unfold modelSplit100_104
  rw [modelIndexLeft modelSplit100_102Length (i := 29) (by decide)]
  unfold modelSplit100_102
  rw [modelIndexLeft modelLeaf100Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3229 := by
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

end Chunk3544

namespace Chunk3545

def targetRow : Rows := [4080, 4080, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3230⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 3230⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 3230⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 3230⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[4080, 4080, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 3230⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[4080, 4080, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5, 11]⟩, 3230⟩, #v[0, 1, 2, 3, 4, 10, 5, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3230]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3230) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1566) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 734) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 318) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexRight modelSplit97_100Length (i := 126) (by decide)]
  unfold modelSplit100_104
  rw [modelIndexLeft modelSplit100_102Length (i := 30) (by decide)]
  unfold modelSplit100_102
  rw [modelIndexLeft modelLeaf100Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3230 := by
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

end Chunk3545

namespace Chunk3546

def targetRow : Rows := [4080, 4080, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3231⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 3231⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 4080, 4080, 3584, 0, 0, 0, 0, 0, 0, 2048, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 9]⟩, 3231⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10]), (⟨[4080, 4080, 4080, 3584, 0, 0, 0, 0, 0, 2048, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 10, 9]⟩, 3231⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 10, 9])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3231]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3231) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1567) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 735) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 319) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexRight modelSplit97_100Length (i := 127) (by decide)]
  unfold modelSplit100_104
  rw [modelIndexLeft modelSplit100_102Length (i := 31) (by decide)]
  unfold modelSplit100_102
  rw [modelIndexLeft modelLeaf100Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3231 := by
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

end Chunk3546

namespace Chunk3547

def targetRow : Rows := [4080, 4080, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3232⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 3232⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 4080, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 3232⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 4080, 4080, 3840, 0, 0, 0, 0, 0, 0, 2048, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 8]⟩, 3232⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10]), (⟨[4080, 4080, 4080, 3840, 0, 0, 0, 0, 0, 2048, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 10, 8]⟩, 3232⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 11, 8, 10, 9]), (⟨[4080, 4080, 4080, 3840, 0, 0, 0, 0, 2048, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10, 8]⟩, 3232⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10, 8])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3232]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3232) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1568) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 736) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 320) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexRight modelSplit97_100Length (i := 128) (by decide)]
  unfold modelSplit100_104
  rw [modelIndexLeft modelSplit100_102Length (i := 32) (by decide)]
  unfold modelSplit100_102
  rw [modelIndexRight modelLeaf100Length (i := 32) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3232 := by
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

end Chunk3547

namespace Chunk3548

def targetRow : Rows := [4080, 4080, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3233⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 3233⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 4080, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 3233⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 4080, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 3233⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 4080, 4080, 3968, 0, 0, 0, 0, 0, 0, 2048, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 7]⟩, 3233⟩, #v[0, 1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10]), (⟨[4080, 4080, 4080, 3968, 0, 0, 0, 0, 0, 2048, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 10, 7]⟩, 3233⟩, #v[0, 1, 2, 3, 4, 5, 6, 11, 7, 8, 10, 9]), (⟨[4080, 4080, 4080, 3968, 0, 0, 0, 0, 2048, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 11, 9, 10, 7]⟩, 3233⟩, #v[0, 1, 2, 3, 4, 5, 6, 11, 7, 9, 10, 8]), (⟨[4080, 4080, 4080, 3968, 0, 0, 0, 2048, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 7]⟩, 3233⟩, #v[0, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 7])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3233]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3233) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1569) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 737) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 321) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexRight modelSplit97_100Length (i := 129) (by decide)]
  unfold modelSplit100_104
  rw [modelIndexLeft modelSplit100_102Length (i := 33) (by decide)]
  unfold modelSplit100_102
  rw [modelIndexRight modelLeaf100Length (i := 33) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3233 := by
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

end Chunk3548

namespace Chunk3549

def targetRow : Rows := [4080, 4080, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3234⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 3234⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 3234⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4080, 4080, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 3234⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[4080, 4080, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 3234⟩, #v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]), (⟨[4080, 4080, 4080, 4032, 0, 0, 0, 0, 0, 0, 2048, 0], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 6]⟩, 3234⟩, #v[0, 1, 2, 3, 4, 5, 11, 6, 7, 8, 9, 10]), (⟨[4080, 4080, 4080, 4032, 0, 0, 0, 0, 0, 2048, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 10, 6]⟩, 3234⟩, #v[0, 1, 2, 3, 4, 5, 11, 6, 7, 8, 10, 9]), (⟨[4080, 4080, 4080, 4032, 0, 0, 0, 0, 2048, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 11, 9, 10, 6]⟩, 3234⟩, #v[0, 1, 2, 3, 4, 5, 11, 6, 7, 9, 10, 8]), (⟨[4080, 4080, 4080, 4032, 0, 0, 0, 2048, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 7, 11, 8, 9, 10, 6]⟩, 3234⟩, #v[0, 1, 2, 3, 4, 5, 11, 6, 8, 9, 10, 7]), (⟨[4080, 4080, 4080, 4032, 0, 0, 2048, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 11, 7, 8, 9, 10, 6]⟩, 3234⟩, #v[0, 1, 2, 3, 4, 5, 11, 7, 8, 9, 10, 6])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3234]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3234) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1570) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 738) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 322) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexRight modelSplit97_100Length (i := 130) (by decide)]
  unfold modelSplit100_104
  rw [modelIndexLeft modelSplit100_102Length (i := 34) (by decide)]
  unfold modelSplit100_102
  rw [modelIndexRight modelLeaf100Length (i := 34) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3234 := by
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

end Chunk3549

namespace Chunk3550

def targetRow : Rows := [4080, 4080, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3235⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 3235⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 3235⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 3235⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[4080, 4080, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 3235⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[4080, 4080, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5, 11]⟩, 3235⟩, #v[0, 1, 2, 3, 4, 10, 5, 6, 7, 8, 9, 11]), (⟨[4080, 4080, 4080, 4064, 0, 0, 0, 0, 0, 0, 2048, 0], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 5]⟩, 3235⟩, #v[0, 1, 2, 3, 4, 11, 5, 6, 7, 8, 9, 10]), (⟨[4080, 4080, 4080, 4064, 0, 0, 0, 0, 0, 2048, 0, 0], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 10, 5]⟩, 3235⟩, #v[0, 1, 2, 3, 4, 11, 5, 6, 7, 8, 10, 9]), (⟨[4080, 4080, 4080, 4064, 0, 0, 0, 0, 2048, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 11, 9, 10, 5]⟩, 3235⟩, #v[0, 1, 2, 3, 4, 11, 5, 6, 7, 9, 10, 8]), (⟨[4080, 4080, 4080, 4064, 0, 0, 0, 2048, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 6, 7, 11, 8, 9, 10, 5]⟩, 3235⟩, #v[0, 1, 2, 3, 4, 11, 5, 6, 8, 9, 10, 7]), (⟨[4080, 4080, 4080, 4064, 0, 0, 2048, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 6, 11, 7, 8, 9, 10, 5]⟩, 3235⟩, #v[0, 1, 2, 3, 4, 11, 5, 7, 8, 9, 10, 6]), (⟨[4080, 4080, 4080, 4064, 0, 2048, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 5]⟩, 3235⟩, #v[0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 5])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3235]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3235) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1571) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 739) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 323) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexRight modelSplit97_100Length (i := 131) (by decide)]
  unfold modelSplit100_104
  rw [modelIndexLeft modelSplit100_102Length (i := 35) (by decide)]
  unfold modelSplit100_102
  rw [modelIndexRight modelLeaf100Length (i := 35) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3235 := by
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

end Chunk3550

namespace Chunk3551

def targetRow : Rows := [4080, 4080, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3236⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 3236⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 3236⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 3236⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 3236⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[4080, 4080, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 3236⟩, #v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[4080, 4080, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 4, 11]⟩, 3236⟩, #v[0, 1, 2, 3, 10, 4, 5, 6, 7, 8, 9, 11]), (⟨[4080, 4080, 4080, 4080, 0, 0, 0, 0, 0, 0, 2048, 0], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 4]⟩, 3236⟩, #v[0, 1, 2, 3, 11, 4, 5, 6, 7, 8, 9, 10]), (⟨[4080, 4080, 4080, 4080, 0, 0, 0, 0, 0, 2048, 0, 0], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 10, 4]⟩, 3236⟩, #v[0, 1, 2, 3, 11, 4, 5, 6, 7, 8, 10, 9]), (⟨[4080, 4080, 4080, 4080, 0, 0, 0, 0, 2048, 0, 0, 0], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 11, 9, 10, 4]⟩, 3236⟩, #v[0, 1, 2, 3, 11, 4, 5, 6, 7, 9, 10, 8]), (⟨[4080, 4080, 4080, 4080, 0, 0, 0, 2048, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 5, 6, 7, 11, 8, 9, 10, 4]⟩, 3236⟩, #v[0, 1, 2, 3, 11, 4, 5, 6, 8, 9, 10, 7]), (⟨[4080, 4080, 4080, 4080, 0, 0, 2048, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 5, 6, 11, 7, 8, 9, 10, 4]⟩, 3236⟩, #v[0, 1, 2, 3, 11, 4, 5, 7, 8, 9, 10, 6]), (⟨[4080, 4080, 4080, 4080, 0, 2048, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 5, 11, 6, 7, 8, 9, 10, 4]⟩, 3236⟩, #v[0, 1, 2, 3, 11, 4, 6, 7, 8, 9, 10, 5]), (⟨[4080, 4080, 4080, 4080, 2048, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4]⟩, 3236⟩, #v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3236]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3236) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1572) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 740) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 324) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexRight modelSplit97_100Length (i := 132) (by decide)]
  unfold modelSplit100_104
  rw [modelIndexLeft modelSplit100_102Length (i := 36) (by decide)]
  unfold modelSplit100_102
  rw [modelIndexRight modelLeaf100Length (i := 36) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3236 := by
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

end Chunk3551

#print axioms Chunk3528.target_located
#print axioms Chunk3528.route_verified
#print axioms Chunk3529.target_located
#print axioms Chunk3529.route_verified
#print axioms Chunk3530.target_located
#print axioms Chunk3530.route_verified
#print axioms Chunk3531.target_located
#print axioms Chunk3531.route_verified
#print axioms Chunk3532.target_located
#print axioms Chunk3532.route_verified
#print axioms Chunk3533.target_located
#print axioms Chunk3533.route_verified
#print axioms Chunk3534.target_located
#print axioms Chunk3534.route_verified
#print axioms Chunk3535.target_located
#print axioms Chunk3535.route_verified
#print axioms Chunk3536.target_located
#print axioms Chunk3536.route_verified
#print axioms Chunk3537.target_located
#print axioms Chunk3537.route_verified
#print axioms Chunk3538.target_located
#print axioms Chunk3538.route_verified
#print axioms Chunk3539.target_located
#print axioms Chunk3539.route_verified
#print axioms Chunk3540.target_located
#print axioms Chunk3540.route_verified
#print axioms Chunk3541.target_located
#print axioms Chunk3541.route_verified
#print axioms Chunk3542.target_located
#print axioms Chunk3542.route_verified
#print axioms Chunk3543.target_located
#print axioms Chunk3543.route_verified
#print axioms Chunk3544.target_located
#print axioms Chunk3544.route_verified
#print axioms Chunk3545.target_located
#print axioms Chunk3545.route_verified
#print axioms Chunk3546.target_located
#print axioms Chunk3546.route_verified
#print axioms Chunk3547.target_located
#print axioms Chunk3547.route_verified
#print axioms Chunk3548.target_located
#print axioms Chunk3548.route_verified
#print axioms Chunk3549.target_located
#print axioms Chunk3549.route_verified
#print axioms Chunk3550.target_located
#print axioms Chunk3550.route_verified
#print axioms Chunk3551.target_located
#print axioms Chunk3551.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
