module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk2640

def targetRow : Rows := [2032, 4080, 4064, 3968, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 4064, 3968, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2360⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4064, 3968, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2360⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 4064, 3968, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 2360⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 4064, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 2360⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 4064, 3968, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2360⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4064, 3968, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2360⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 4064, 3968, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 2360⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 4064, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 2360⟩, #v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2360]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2360) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 696) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 696) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexRight modelSplit65_71Length (i := 280) (by decide)]
  unfold modelSplit71_78
  rw [modelIndexLeft modelSplit71_74Length (i := 88) (by decide)]
  unfold modelSplit71_74
  rw [modelIndexRight modelLeaf71Length (i := 88) (by decide)]
  unfold modelSplit72_74
  rw [modelIndexRight modelLeaf72Length (i := 56) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2360 := by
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

end Chunk2640

namespace Chunk2641

def targetRow : Rows := [2032, 4080, 4064, 4032, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 4064, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2361⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4064, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2361⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 4064, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2361⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 4064, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 2361⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[2032, 4080, 4064, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 2361⟩, #v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]), (⟨[4080, 2032, 4064, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2361⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4064, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2361⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 4064, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2361⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 4064, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 2361⟩, #v[1, 0, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[4080, 2032, 4064, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 2361⟩, #v[1, 0, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2361]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2361) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 697) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 697) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexRight modelSplit65_71Length (i := 281) (by decide)]
  unfold modelSplit71_78
  rw [modelIndexLeft modelSplit71_74Length (i := 89) (by decide)]
  unfold modelSplit71_74
  rw [modelIndexRight modelLeaf71Length (i := 89) (by decide)]
  unfold modelSplit72_74
  rw [modelIndexRight modelLeaf72Length (i := 57) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2361 := by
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

end Chunk2641

namespace Chunk2642

def targetRow : Rows := [2032, 4080, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2362⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2362⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2362⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2362⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 2362⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[2032, 4080, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5, 11]⟩, 2362⟩, #v[0, 1, 2, 3, 4, 10, 5, 6, 7, 8, 9, 11]), (⟨[4080, 2032, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2362⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2362⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2362⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2362⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 2362⟩, #v[1, 0, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[4080, 2032, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 9, 10, 5, 11]⟩, 2362⟩, #v[1, 0, 2, 3, 4, 10, 5, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2362]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2362) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 698) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 698) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexRight modelSplit65_71Length (i := 282) (by decide)]
  unfold modelSplit71_78
  rw [modelIndexLeft modelSplit71_74Length (i := 90) (by decide)]
  unfold modelSplit71_74
  rw [modelIndexRight modelLeaf71Length (i := 90) (by decide)]
  unfold modelSplit72_74
  rw [modelIndexRight modelLeaf72Length (i := 58) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2362 := by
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

end Chunk2642

namespace Chunk2643

def targetRow : Rows := [2032, 4080, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2363⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2363⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2363⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2363⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 2363⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2363⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2363⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2363⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2363⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 2363⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[4080, 4080, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2363⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 2, 0, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2363⟩, #v[2, 0, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 2, 0, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2363⟩, #v[2, 0, 1, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 2, 0, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2363⟩, #v[2, 0, 1, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 2, 0, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 2363⟩, #v[2, 0, 1, 3, 8, 4, 5, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2363]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2363) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 699) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 699) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexRight modelSplit65_71Length (i := 283) (by decide)]
  unfold modelSplit71_78
  rw [modelIndexLeft modelSplit71_74Length (i := 91) (by decide)]
  unfold modelSplit71_74
  rw [modelIndexRight modelLeaf71Length (i := 91) (by decide)]
  unfold modelSplit72_74
  rw [modelIndexRight modelLeaf72Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2363 := by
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

end Chunk2643

namespace Chunk2644

def targetRow : Rows := [2032, 4080, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2364⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2364⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2364⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2364⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 4080, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2364⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2364⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2364]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2364) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 700) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 700) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexRight modelSplit65_71Length (i := 284) (by decide)]
  unfold modelSplit71_78
  rw [modelIndexLeft modelSplit71_74Length (i := 92) (by decide)]
  unfold modelSplit71_74
  rw [modelIndexRight modelLeaf71Length (i := 92) (by decide)]
  unfold modelSplit72_74
  rw [modelIndexRight modelLeaf72Length (i := 60) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2364 := by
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

end Chunk2644

namespace Chunk2645

def targetRow : Rows := [2032, 4080, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2365⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2365⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2365⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2365⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2365⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2365⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2365⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2365⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 1792, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2365⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 1792, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 2, 0, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2365⟩, #v[2, 0, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 1792, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 2, 0, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2365⟩, #v[2, 0, 1, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 1792, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 2, 0, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2365⟩, #v[2, 0, 1, 3, 7, 4, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2365]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2365) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 701) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 701) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexRight modelSplit65_71Length (i := 285) (by decide)]
  unfold modelSplit71_78
  rw [modelIndexLeft modelSplit71_74Length (i := 93) (by decide)]
  unfold modelSplit71_74
  rw [modelIndexRight modelLeaf71Length (i := 93) (by decide)]
  unfold modelSplit72_74
  rw [modelIndexRight modelLeaf72Length (i := 61) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2365 := by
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

end Chunk2645

namespace Chunk2646

def targetRow : Rows := [2032, 4080, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2366⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2366⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 2366⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2366⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2366⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 4080, 1792, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 2366⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 4080, 2032, 1792, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2366⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 1792, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2366⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 4080, 2032, 1792, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 2366⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2366]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2366) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 702) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 702) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexRight modelSplit65_71Length (i := 286) (by decide)]
  unfold modelSplit71_78
  rw [modelIndexLeft modelSplit71_74Length (i := 94) (by decide)]
  unfold modelSplit71_74
  rw [modelIndexRight modelLeaf71Length (i := 94) (by decide)]
  unfold modelSplit72_74
  rw [modelIndexRight modelLeaf72Length (i := 62) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2366 := by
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

end Chunk2646

namespace Chunk2647

def targetRow : Rows := [2032, 4080, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2367⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2367⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2367⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2367⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2367⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2367⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2367⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 2, 0, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2367⟩, #v[2, 0, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 2, 0, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2367⟩, #v[2, 0, 1, 3, 6, 4, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2367]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2367) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 703) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 703) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexRight modelSplit65_71Length (i := 287) (by decide)]
  unfold modelSplit71_78
  rw [modelIndexLeft modelSplit71_74Length (i := 95) (by decide)]
  unfold modelSplit71_74
  rw [modelIndexRight modelLeaf71Length (i := 95) (by decide)]
  unfold modelSplit72_74
  rw [modelIndexRight modelLeaf72Length (i := 63) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2367 := by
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

end Chunk2647

namespace Chunk2648

def targetRow : Rows := [2032, 4080, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2368⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2368⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 2368⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 2368⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2368⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2368⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 2368⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 4080, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 2368⟩, #v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2368⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 2, 0, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2368⟩, #v[2, 0, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 2, 0, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 2368⟩, #v[2, 0, 1, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 4080, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 2, 0, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 2368⟩, #v[2, 0, 1, 3, 4, 5, 6, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2368]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2368) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 704) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 704) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexRight modelSplit65_71Length (i := 288) (by decide)]
  unfold modelSplit71_78
  rw [modelIndexRight modelSplit71_74Length (i := 96) (by decide)]
  unfold modelSplit74_78
  rw [modelIndexLeft modelSplit74_76Length (i := 0) (by decide)]
  unfold modelSplit74_76
  rw [modelIndexLeft modelLeaf74Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2368 := by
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

end Chunk2648

namespace Chunk2649

def targetRow : Rows := [2032, 4080, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2369⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2369⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2369⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2369⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2369⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 2, 0, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2369⟩, #v[2, 0, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2369]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2369) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 705) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 705) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexRight modelSplit65_71Length (i := 289) (by decide)]
  unfold modelSplit71_78
  rw [modelIndexRight modelSplit71_74Length (i := 97) (by decide)]
  unfold modelSplit74_78
  rw [modelIndexLeft modelSplit74_76Length (i := 1) (by decide)]
  unfold modelSplit74_76
  rw [modelIndexLeft modelLeaf74Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2369 := by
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

end Chunk2649

namespace Chunk2650

def targetRow : Rows := [2032, 4080, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2370⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2370⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2370⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 2370⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[2032, 4080, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 2370⟩, #v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]), (⟨[4080, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2370⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2370⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2370⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 2370⟩, #v[1, 0, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[4080, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 2370⟩, #v[1, 0, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]), (⟨[4080, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2370⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 2, 0, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2370⟩, #v[2, 0, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 2, 0, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2370⟩, #v[2, 0, 1, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4080, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 2, 0, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 2370⟩, #v[2, 0, 1, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[4080, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 2, 0, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 2370⟩, #v[2, 0, 1, 3, 4, 5, 10, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2370]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2370) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 706) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 706) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexRight modelSplit65_71Length (i := 290) (by decide)]
  unfold modelSplit71_78
  rw [modelIndexRight modelSplit71_74Length (i := 98) (by decide)]
  unfold modelSplit74_78
  rw [modelIndexLeft modelSplit74_76Length (i := 2) (by decide)]
  unfold modelSplit74_76
  rw [modelIndexLeft modelLeaf74Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2370 := by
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

end Chunk2650

namespace Chunk2651

def targetRow : Rows := [2032, 4080, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2371⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2371⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2371⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2371]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2371) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 707) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 707) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexRight modelSplit65_71Length (i := 291) (by decide)]
  unfold modelSplit71_78
  rw [modelIndexRight modelSplit71_74Length (i := 99) (by decide)]
  unfold modelSplit74_78
  rw [modelIndexLeft modelSplit74_76Length (i := 3) (by decide)]
  unfold modelSplit74_76
  rw [modelIndexLeft modelLeaf74Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2371 := by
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

end Chunk2651

namespace Chunk2652

def targetRow : Rows := [2032, 4080, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2372⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2372⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2372⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2372⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 2372⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[2032, 4080, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5, 11]⟩, 2372⟩, #v[0, 1, 2, 3, 4, 10, 5, 6, 7, 8, 9, 11]), (⟨[4080, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2372⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2372⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2372⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2372⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 2372⟩, #v[1, 0, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[4080, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 9, 10, 5, 11]⟩, 2372⟩, #v[1, 0, 2, 3, 4, 10, 5, 6, 7, 8, 9, 11]), (⟨[4080, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2372⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 2, 0, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2372⟩, #v[2, 0, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 2, 0, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2372⟩, #v[2, 0, 1, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 2, 0, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2372⟩, #v[2, 0, 1, 3, 4, 8, 5, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2372]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2372) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 708) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 708) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexRight modelSplit65_71Length (i := 292) (by decide)]
  unfold modelSplit71_78
  rw [modelIndexRight modelSplit71_74Length (i := 100) (by decide)]
  unfold modelSplit74_78
  rw [modelIndexLeft modelSplit74_76Length (i := 4) (by decide)]
  unfold modelSplit74_76
  rw [modelIndexLeft modelLeaf74Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2372 := by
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

end Chunk2652

namespace Chunk2653

def targetRow : Rows := [2032, 4080, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 2, 0, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 2372⟩, #v[2, 0, 1, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[4080, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 2, 0, 3, 4, 6, 7, 8, 9, 10, 5, 11]⟩, 2372⟩, #v[2, 0, 1, 3, 4, 10, 5, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2372]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2372) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 708) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 708) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexRight modelSplit65_71Length (i := 292) (by decide)]
  unfold modelSplit71_78
  rw [modelIndexRight modelSplit71_74Length (i := 100) (by decide)]
  unfold modelSplit74_78
  rw [modelIndexLeft modelSplit74_76Length (i := 4) (by decide)]
  unfold modelSplit74_76
  rw [modelIndexLeft modelLeaf74Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2372 := by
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

end Chunk2653

namespace Chunk2654

def targetRow : Rows := [2032, 4080, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2373⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2373⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2373⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2373⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 4080, 2032, 3584, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2373⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 3584, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2373⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2373]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2373) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 709) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 709) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexRight modelSplit65_71Length (i := 293) (by decide)]
  unfold modelSplit71_78
  rw [modelIndexRight modelSplit71_74Length (i := 101) (by decide)]
  unfold modelSplit74_78
  rw [modelIndexLeft modelSplit74_76Length (i := 5) (by decide)]
  unfold modelSplit74_76
  rw [modelIndexLeft modelLeaf74Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2373 := by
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

end Chunk2654

namespace Chunk2655

def targetRow : Rows := [2032, 4080, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2374⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2374⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 2374⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2374⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2374⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 2374⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 4080, 2032, 3840, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2374⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 3840, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2374⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 4080, 2032, 3840, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 2374⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2374]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2374) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 710) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 710) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexRight modelSplit65_71Length (i := 294) (by decide)]
  unfold modelSplit71_78
  rw [modelIndexRight modelSplit71_74Length (i := 102) (by decide)]
  unfold modelSplit74_78
  rw [modelIndexLeft modelSplit74_76Length (i := 6) (by decide)]
  unfold modelSplit74_76
  rw [modelIndexLeft modelLeaf74Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2374 := by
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

end Chunk2655

namespace Chunk2656

def targetRow : Rows := [2032, 4080, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2375⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2375⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 2375⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 2375⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2375⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2375⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 2375⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 2375⟩, #v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 4080, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2375⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 2, 0, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2375⟩, #v[2, 0, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 4080, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 2, 0, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 2375⟩, #v[2, 0, 1, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 4080, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 2, 0, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 2375⟩, #v[2, 0, 1, 3, 4, 5, 6, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2375]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2375) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 711) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 711) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexRight modelSplit65_71Length (i := 295) (by decide)]
  unfold modelSplit71_78
  rw [modelIndexRight modelSplit71_74Length (i := 103) (by decide)]
  unfold modelSplit74_78
  rw [modelIndexLeft modelSplit74_76Length (i := 7) (by decide)]
  unfold modelSplit74_76
  rw [modelIndexLeft modelLeaf74Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2375 := by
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

end Chunk2656

namespace Chunk2657

def targetRow : Rows := [2032, 4080, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2376⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2376⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2376⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 2376⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[2032, 4080, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 2376⟩, #v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]), (⟨[4080, 2032, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2376⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2376⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2376⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 2376⟩, #v[1, 0, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[4080, 2032, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 2376⟩, #v[1, 0, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]), (⟨[4080, 4080, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2376⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 2, 0, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2376⟩, #v[2, 0, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 2, 0, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2376⟩, #v[2, 0, 1, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4080, 4080, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 2, 0, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 2376⟩, #v[2, 0, 1, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[4080, 4080, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 2, 0, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 2376⟩, #v[2, 0, 1, 3, 4, 5, 10, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2376]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2376) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 712) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 712) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexRight modelSplit65_71Length (i := 296) (by decide)]
  unfold modelSplit71_78
  rw [modelIndexRight modelSplit71_74Length (i := 104) (by decide)]
  unfold modelSplit74_78
  rw [modelIndexLeft modelSplit74_76Length (i := 8) (by decide)]
  unfold modelSplit74_76
  rw [modelIndexLeft modelLeaf74Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2376 := by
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

end Chunk2657

namespace Chunk2658

def targetRow : Rows := [2032, 4080, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2377⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2377⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2377⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2377⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 2377⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[2032, 4080, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5, 11]⟩, 2377⟩, #v[0, 1, 2, 3, 4, 10, 5, 6, 7, 8, 9, 11]), (⟨[4080, 2032, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2377⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2377⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2377⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2377⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 2377⟩, #v[1, 0, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[4080, 2032, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 9, 10, 5, 11]⟩, 2377⟩, #v[1, 0, 2, 3, 4, 10, 5, 6, 7, 8, 9, 11]), (⟨[4080, 4080, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2377⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 2, 0, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2377⟩, #v[2, 0, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 2, 0, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2377⟩, #v[2, 0, 1, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 2, 0, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2377⟩, #v[2, 0, 1, 3, 4, 8, 5, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2377]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2377) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 713) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 713) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexRight modelSplit65_71Length (i := 297) (by decide)]
  unfold modelSplit71_78
  rw [modelIndexRight modelSplit71_74Length (i := 105) (by decide)]
  unfold modelSplit74_78
  rw [modelIndexLeft modelSplit74_76Length (i := 9) (by decide)]
  unfold modelSplit74_76
  rw [modelIndexLeft modelLeaf74Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2377 := by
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

end Chunk2658

namespace Chunk2659

def targetRow : Rows := [2032, 4080, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 2, 0, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 2377⟩, #v[2, 0, 1, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[4080, 4080, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 2, 0, 3, 4, 6, 7, 8, 9, 10, 5, 11]⟩, 2377⟩, #v[2, 0, 1, 3, 4, 10, 5, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2377]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2377) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 713) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 713) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexRight modelSplit65_71Length (i := 297) (by decide)]
  unfold modelSplit71_78
  rw [modelIndexRight modelSplit71_74Length (i := 105) (by decide)]
  unfold modelSplit74_78
  rw [modelIndexLeft modelSplit74_76Length (i := 9) (by decide)]
  unfold modelSplit74_76
  rw [modelIndexLeft modelLeaf74Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2377 := by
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

end Chunk2659

namespace Chunk2660

def targetRow : Rows := [2032, 4080, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2378⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2378⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2378⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2378⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 2378⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 2378⟩, #v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[2032, 4080, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 4, 11]⟩, 2378⟩, #v[0, 1, 2, 3, 10, 4, 5, 6, 7, 8, 9, 11]), (⟨[4080, 2032, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2378⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2378⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2378⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2378⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 2378⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 2378⟩, #v[1, 0, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[4080, 2032, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 9, 10, 4, 11]⟩, 2378⟩, #v[1, 0, 2, 3, 10, 4, 5, 6, 7, 8, 9, 11]), (⟨[4080, 4080, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2378⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 2, 0, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2378⟩, #v[2, 0, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2378]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2378) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 714) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 714) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexRight modelSplit65_71Length (i := 298) (by decide)]
  unfold modelSplit71_78
  rw [modelIndexRight modelSplit71_74Length (i := 106) (by decide)]
  unfold modelSplit74_78
  rw [modelIndexLeft modelSplit74_76Length (i := 10) (by decide)]
  unfold modelSplit74_76
  rw [modelIndexLeft modelLeaf74Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2378 := by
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

end Chunk2660

namespace Chunk2661

def targetRow : Rows := [2032, 4080, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 2, 0, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2378⟩, #v[2, 0, 1, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 2, 0, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2378⟩, #v[2, 0, 1, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 2, 0, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 2378⟩, #v[2, 0, 1, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[4080, 4080, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 2, 0, 3, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 2378⟩, #v[2, 0, 1, 3, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[4080, 4080, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 2, 0, 3, 5, 6, 7, 8, 9, 10, 4, 11]⟩, 2378⟩, #v[2, 0, 1, 3, 10, 4, 5, 6, 7, 8, 9, 11]), (⟨[4080, 4080, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2378⟩, #v[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 2, 3, 0, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2378⟩, #v[3, 0, 1, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 2, 3, 0, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2378⟩, #v[3, 0, 1, 2, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 2, 3, 0, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2378⟩, #v[3, 0, 1, 2, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 2, 3, 0, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 2378⟩, #v[3, 0, 1, 2, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[4080, 4080, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 2, 3, 0, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 2378⟩, #v[3, 0, 1, 2, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[4080, 4080, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 4, 11]⟩, 2378⟩, #v[3, 0, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2378]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2378) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 714) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 714) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexRight modelSplit65_71Length (i := 298) (by decide)]
  unfold modelSplit71_78
  rw [modelIndexRight modelSplit71_74Length (i := 106) (by decide)]
  unfold modelSplit74_78
  rw [modelIndexLeft modelSplit74_76Length (i := 10) (by decide)]
  unfold modelSplit74_76
  rw [modelIndexLeft modelLeaf74Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2378 := by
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

end Chunk2661

namespace Chunk2662

def targetRow : Rows := [2040, 2024, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 2024, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2379⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2379]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2379) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 715) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 715) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexRight modelSplit65_71Length (i := 299) (by decide)]
  unfold modelSplit71_78
  rw [modelIndexRight modelSplit71_74Length (i := 107) (by decide)]
  unfold modelSplit74_78
  rw [modelIndexLeft modelSplit74_76Length (i := 11) (by decide)]
  unfold modelSplit74_76
  rw [modelIndexLeft modelLeaf74Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2379 := by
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

end Chunk2662

namespace Chunk2663

def targetRow : Rows := [2040, 2024, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 2024, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2380⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 2024, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2380⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2040, 2024, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2380⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2040, 2024, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2380⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2380]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2380) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 716) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 716) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexRight modelSplit65_71Length (i := 300) (by decide)]
  unfold modelSplit71_78
  rw [modelIndexRight modelSplit71_74Length (i := 108) (by decide)]
  unfold modelSplit74_78
  rw [modelIndexLeft modelSplit74_76Length (i := 12) (by decide)]
  unfold modelSplit74_76
  rw [modelIndexLeft modelLeaf74Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2380 := by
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

end Chunk2663

#print axioms Chunk2640.target_located
#print axioms Chunk2640.route_verified
#print axioms Chunk2641.target_located
#print axioms Chunk2641.route_verified
#print axioms Chunk2642.target_located
#print axioms Chunk2642.route_verified
#print axioms Chunk2643.target_located
#print axioms Chunk2643.route_verified
#print axioms Chunk2644.target_located
#print axioms Chunk2644.route_verified
#print axioms Chunk2645.target_located
#print axioms Chunk2645.route_verified
#print axioms Chunk2646.target_located
#print axioms Chunk2646.route_verified
#print axioms Chunk2647.target_located
#print axioms Chunk2647.route_verified
#print axioms Chunk2648.target_located
#print axioms Chunk2648.route_verified
#print axioms Chunk2649.target_located
#print axioms Chunk2649.route_verified
#print axioms Chunk2650.target_located
#print axioms Chunk2650.route_verified
#print axioms Chunk2651.target_located
#print axioms Chunk2651.route_verified
#print axioms Chunk2652.target_located
#print axioms Chunk2652.route_verified
#print axioms Chunk2653.target_located
#print axioms Chunk2653.route_verified
#print axioms Chunk2654.target_located
#print axioms Chunk2654.route_verified
#print axioms Chunk2655.target_located
#print axioms Chunk2655.route_verified
#print axioms Chunk2656.target_located
#print axioms Chunk2656.route_verified
#print axioms Chunk2657.target_located
#print axioms Chunk2657.route_verified
#print axioms Chunk2658.target_located
#print axioms Chunk2658.route_verified
#print axioms Chunk2659.target_located
#print axioms Chunk2659.route_verified
#print axioms Chunk2660.target_located
#print axioms Chunk2660.route_verified
#print axioms Chunk2661.target_located
#print axioms Chunk2661.route_verified
#print axioms Chunk2662.target_located
#print axioms Chunk2662.route_verified
#print axioms Chunk2663.target_located
#print axioms Chunk2663.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
