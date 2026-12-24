module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0048

def targetRow : Rows := [1008, 1520, 3696, 1920, 0, 0, 0, 0, 0, 0, 0, 1584]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1520, 3696, 1920, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 48⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3696, 1920, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 48⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3696, 1920, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 48⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[48]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 48) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 48) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 48) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 48) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 48) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexRight modelLeaf00Length (i := 48) (by decide)]
  unfold modelSplit01_03
  rw [modelIndexLeft modelLeaf01Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 48 := by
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

end Chunk0048

namespace Chunk0049

def targetRow : Rows := [1008, 1520, 3696, 3968, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1520, 3696, 3968, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 49⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3696, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 49⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[49]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 49) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 49) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 49) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 49) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 49) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexRight modelLeaf00Length (i := 49) (by decide)]
  unfold modelSplit01_03
  rw [modelIndexLeft modelLeaf01Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 49 := by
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

end Chunk0049

namespace Chunk0050

def targetRow : Rows := [1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 50⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 50⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 50⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[50]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 50) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 50) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 50) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 50) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 50) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexRight modelLeaf00Length (i := 50) (by decide)]
  unfold modelSplit01_03
  rw [modelIndexLeft modelLeaf01Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 50 := by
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

end Chunk0050

namespace Chunk0051

def targetRow : Rows := [1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 51⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 51⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 51⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 51⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 51⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 51⟩, #v[0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 2, 1, 3, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 51⟩, #v[0, 2, 1, 3, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 2, 1, 3, 5, 6, 7, 4, 9, 8, 10, 11]⟩, 51⟩, #v[0, 2, 1, 3, 7, 4, 5, 6, 9, 8, 10, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 51⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[2, 0, 1, 3, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 51⟩, #v[1, 2, 0, 3, 5, 4, 6, 7, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[2, 0, 1, 3, 5, 6, 4, 7, 9, 10, 8, 11]⟩, 51⟩, #v[1, 2, 0, 3, 6, 4, 5, 7, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[2, 0, 1, 3, 5, 6, 7, 4, 9, 10, 8, 11]⟩, 51⟩, #v[1, 2, 0, 3, 7, 4, 5, 6, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[51]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 51) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 51) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 51) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 51) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 51) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexRight modelLeaf00Length (i := 51) (by decide)]
  unfold modelSplit01_03
  rw [modelIndexLeft modelLeaf01Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 51 := by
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

end Chunk0051

namespace Chunk0052

def targetRow : Rows := [1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 52⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 52⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 52⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 52⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 52⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 52⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 52⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 52⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 2, 1, 3, 6, 4, 5, 7, 9, 8, 10, 11]⟩, 52⟩, #v[0, 2, 1, 3, 5, 6, 4, 7, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 2, 1, 3, 4, 6, 7, 5, 9, 8, 10, 11]⟩, 52⟩, #v[0, 2, 1, 3, 4, 7, 5, 6, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 2, 1, 3, 6, 4, 7, 5, 9, 8, 10, 11]⟩, 52⟩, #v[0, 2, 1, 3, 5, 7, 4, 6, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 2, 1, 3, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 52⟩, #v[0, 2, 1, 3, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 52⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[2, 0, 1, 3, 4, 6, 5, 7, 9, 10, 8, 11]⟩, 52⟩, #v[1, 2, 0, 3, 4, 6, 5, 7, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[2, 0, 1, 3, 6, 4, 5, 7, 9, 10, 8, 11]⟩, 52⟩, #v[1, 2, 0, 3, 5, 6, 4, 7, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[2, 0, 1, 3, 4, 6, 7, 5, 9, 10, 8, 11]⟩, 52⟩, #v[1, 2, 0, 3, 4, 7, 5, 6, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[52]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 52) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 52) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 52) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 52) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 52) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexRight modelLeaf00Length (i := 52) (by decide)]
  unfold modelSplit01_03
  rw [modelIndexLeft modelLeaf01Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 52 := by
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

end Chunk0052

namespace Chunk0053

def targetRow : Rows := [1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[2, 0, 1, 3, 6, 4, 7, 5, 9, 10, 8, 11]⟩, 52⟩, #v[1, 2, 0, 3, 5, 7, 4, 6, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[2, 0, 1, 3, 6, 7, 4, 5, 9, 10, 8, 11]⟩, 52⟩, #v[1, 2, 0, 3, 6, 7, 4, 5, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[52]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 52) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 52) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 52) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 52) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 52) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexRight modelLeaf00Length (i := 52) (by decide)]
  unfold modelSplit01_03
  rw [modelIndexLeft modelLeaf01Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 52 := by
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

end Chunk0053

namespace Chunk0054

def targetRow : Rows := [1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 53⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 53⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 53⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 53⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 53⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 53⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[0, 2, 1, 3, 4, 7, 5, 6, 9, 8, 10, 11]⟩, 53⟩, #v[0, 2, 1, 3, 4, 6, 7, 5, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 2, 1, 3, 7, 4, 5, 6, 9, 8, 10, 11]⟩, 53⟩, #v[0, 2, 1, 3, 5, 6, 7, 4, 9, 8, 10, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 53⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[2, 0, 1, 3, 4, 5, 7, 6, 9, 10, 8, 11]⟩, 53⟩, #v[1, 2, 0, 3, 4, 5, 7, 6, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[2, 0, 1, 3, 4, 7, 5, 6, 9, 10, 8, 11]⟩, 53⟩, #v[1, 2, 0, 3, 4, 6, 7, 5, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[2, 0, 1, 3, 7, 4, 5, 6, 9, 10, 8, 11]⟩, 53⟩, #v[1, 2, 0, 3, 5, 6, 7, 4, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[53]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 53) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 53) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 53) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 53) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 53) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexRight modelLeaf00Length (i := 53) (by decide)]
  unfold modelSplit01_03
  rw [modelIndexLeft modelLeaf01Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 53 := by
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

end Chunk0054

namespace Chunk0055

def targetRow : Rows := [1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 54⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 54⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 54⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[54]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 54) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 54) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 54) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 54) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 54) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexRight modelLeaf00Length (i := 54) (by decide)]
  unfold modelSplit01_03
  rw [modelIndexLeft modelLeaf01Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 54 := by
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

end Chunk0055

namespace Chunk0056

def targetRow : Rows := [1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 55⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 55⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 55⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 55⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 55⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[2, 1, 0, 3, 4, 5, 6, 7, 10, 9, 8, 11]⟩, 55⟩, #v[2, 1, 0, 3, 4, 5, 6, 7, 10, 9, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[55]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 55) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 55) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 55) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 55) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 55) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexRight modelLeaf00Length (i := 55) (by decide)]
  unfold modelSplit01_03
  rw [modelIndexLeft modelLeaf01Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 55 := by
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

end Chunk0056

namespace Chunk0057

def targetRow : Rows := [1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 528]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 56⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 56⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 56⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 56⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 56⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 56⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 10, 9, 11]⟩, 56⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 10, 9, 11]⟩, 56⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 10, 9, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 56⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 56⟩, #v[0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 2, 1, 3, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 56⟩, #v[0, 2, 1, 3, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 2, 1, 3, 5, 6, 7, 4, 9, 8, 10, 11]⟩, 56⟩, #v[0, 2, 1, 3, 7, 4, 5, 6, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 56⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[1, 2, 0, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 56⟩, #v[2, 0, 1, 3, 5, 4, 6, 7, 9, 10, 8, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[1, 2, 0, 3, 5, 6, 4, 7, 10, 8, 9, 11]⟩, 56⟩, #v[2, 0, 1, 3, 6, 4, 5, 7, 9, 10, 8, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[1, 2, 0, 3, 5, 6, 7, 4, 10, 8, 9, 11]⟩, 56⟩, #v[2, 0, 1, 3, 7, 4, 5, 6, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[56]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 56) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 56) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 56) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 56) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 56) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexRight modelLeaf00Length (i := 56) (by decide)]
  unfold modelSplit01_03
  rw [modelIndexLeft modelLeaf01Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 56 := by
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

end Chunk0057

namespace Chunk0058

def targetRow : Rows := [1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 528]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 56⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[2, 0, 1, 3, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 56⟩, #v[1, 2, 0, 3, 5, 4, 6, 7, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[2, 0, 1, 3, 5, 6, 4, 7, 9, 10, 8, 11]⟩, 56⟩, #v[1, 2, 0, 3, 6, 4, 5, 7, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[2, 0, 1, 3, 5, 6, 7, 4, 9, 10, 8, 11]⟩, 56⟩, #v[1, 2, 0, 3, 7, 4, 5, 6, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[2, 1, 0, 3, 4, 5, 6, 7, 10, 9, 8, 11]⟩, 56⟩, #v[2, 1, 0, 3, 4, 5, 6, 7, 10, 9, 8, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[2, 1, 0, 3, 5, 4, 6, 7, 10, 9, 8, 11]⟩, 56⟩, #v[2, 1, 0, 3, 5, 4, 6, 7, 10, 9, 8, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[2, 1, 0, 3, 5, 6, 4, 7, 10, 9, 8, 11]⟩, 56⟩, #v[2, 1, 0, 3, 6, 4, 5, 7, 10, 9, 8, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[2, 1, 0, 3, 5, 6, 7, 4, 10, 9, 8, 11]⟩, 56⟩, #v[2, 1, 0, 3, 7, 4, 5, 6, 10, 9, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[56]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 56) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 56) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 56) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 56) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 56) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexRight modelLeaf00Length (i := 56) (by decide)]
  unfold modelSplit01_03
  rw [modelIndexLeft modelLeaf01Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 56 := by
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

end Chunk0058

namespace Chunk0059

def targetRow : Rows := [1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 560]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 57⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 57⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 57⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 57⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 57⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 57⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 57⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 57⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]⟩, 57⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 10, 9, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 10, 9, 11]⟩, 57⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 10, 9, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 10, 9, 11]⟩, 57⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 10, 9, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 10, 9, 11]⟩, 57⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 10, 9, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 57⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 57⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 2, 1, 3, 6, 4, 5, 7, 9, 8, 10, 11]⟩, 57⟩, #v[0, 2, 1, 3, 5, 6, 4, 7, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[0, 2, 1, 3, 4, 6, 7, 5, 9, 8, 10, 11]⟩, 57⟩, #v[0, 2, 1, 3, 4, 7, 5, 6, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[57]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 57) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 57) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 57) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 57) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 57) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexRight modelLeaf00Length (i := 57) (by decide)]
  unfold modelSplit01_03
  rw [modelIndexLeft modelLeaf01Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 57 := by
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

end Chunk0059

namespace Chunk0060

def targetRow : Rows := [1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 560]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 2, 1, 3, 6, 4, 7, 5, 9, 8, 10, 11]⟩, 57⟩, #v[0, 2, 1, 3, 5, 7, 4, 6, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 2, 1, 3, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 57⟩, #v[0, 2, 1, 3, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 57⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[1, 2, 0, 3, 4, 6, 5, 7, 10, 8, 9, 11]⟩, 57⟩, #v[2, 0, 1, 3, 4, 6, 5, 7, 9, 10, 8, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[1, 2, 0, 3, 6, 4, 5, 7, 10, 8, 9, 11]⟩, 57⟩, #v[2, 0, 1, 3, 5, 6, 4, 7, 9, 10, 8, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[1, 2, 0, 3, 4, 6, 7, 5, 10, 8, 9, 11]⟩, 57⟩, #v[2, 0, 1, 3, 4, 7, 5, 6, 9, 10, 8, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[1, 2, 0, 3, 6, 4, 7, 5, 10, 8, 9, 11]⟩, 57⟩, #v[2, 0, 1, 3, 5, 7, 4, 6, 9, 10, 8, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[1, 2, 0, 3, 6, 7, 4, 5, 10, 8, 9, 11]⟩, 57⟩, #v[2, 0, 1, 3, 6, 7, 4, 5, 9, 10, 8, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 57⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[2, 0, 1, 3, 4, 6, 5, 7, 9, 10, 8, 11]⟩, 57⟩, #v[1, 2, 0, 3, 4, 6, 5, 7, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[2, 0, 1, 3, 6, 4, 5, 7, 9, 10, 8, 11]⟩, 57⟩, #v[1, 2, 0, 3, 5, 6, 4, 7, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[2, 0, 1, 3, 4, 6, 7, 5, 9, 10, 8, 11]⟩, 57⟩, #v[1, 2, 0, 3, 4, 7, 5, 6, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[2, 0, 1, 3, 6, 4, 7, 5, 9, 10, 8, 11]⟩, 57⟩, #v[1, 2, 0, 3, 5, 7, 4, 6, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[2, 0, 1, 3, 6, 7, 4, 5, 9, 10, 8, 11]⟩, 57⟩, #v[1, 2, 0, 3, 6, 7, 4, 5, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[2, 1, 0, 3, 4, 5, 6, 7, 10, 9, 8, 11]⟩, 57⟩, #v[2, 1, 0, 3, 4, 5, 6, 7, 10, 9, 8, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[2, 1, 0, 3, 4, 6, 5, 7, 10, 9, 8, 11]⟩, 57⟩, #v[2, 1, 0, 3, 4, 6, 5, 7, 10, 9, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[57]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 57) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 57) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 57) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 57) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 57) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexRight modelLeaf00Length (i := 57) (by decide)]
  unfold modelSplit01_03
  rw [modelIndexLeft modelLeaf01Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 57 := by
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

end Chunk0060

namespace Chunk0061

def targetRow : Rows := [1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 560]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[2, 1, 0, 3, 6, 4, 5, 7, 10, 9, 8, 11]⟩, 57⟩, #v[2, 1, 0, 3, 5, 6, 4, 7, 10, 9, 8, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[2, 1, 0, 3, 4, 6, 7, 5, 10, 9, 8, 11]⟩, 57⟩, #v[2, 1, 0, 3, 4, 7, 5, 6, 10, 9, 8, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[2, 1, 0, 3, 6, 4, 7, 5, 10, 9, 8, 11]⟩, 57⟩, #v[2, 1, 0, 3, 5, 7, 4, 6, 10, 9, 8, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[2, 1, 0, 3, 6, 7, 4, 5, 10, 9, 8, 11]⟩, 57⟩, #v[2, 1, 0, 3, 6, 7, 4, 5, 10, 9, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[57]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 57) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 57) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 57) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 57) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 57) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexRight modelLeaf00Length (i := 57) (by decide)]
  unfold modelSplit01_03
  rw [modelIndexLeft modelLeaf01Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 57 := by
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

end Chunk0061

namespace Chunk0062

def targetRow : Rows := [1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 624]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 58⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 58⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 58⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 58⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 58⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 58⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 10, 9, 11]⟩, 58⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 10, 9, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 10, 9, 11]⟩, 58⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 10, 9, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 58⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 58⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[0, 2, 1, 3, 4, 7, 5, 6, 9, 8, 10, 11]⟩, 58⟩, #v[0, 2, 1, 3, 4, 6, 7, 5, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 2, 1, 3, 7, 4, 5, 6, 9, 8, 10, 11]⟩, 58⟩, #v[0, 2, 1, 3, 5, 6, 7, 4, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 58⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[1, 2, 0, 3, 4, 5, 7, 6, 10, 8, 9, 11]⟩, 58⟩, #v[2, 0, 1, 3, 4, 5, 7, 6, 9, 10, 8, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[1, 2, 0, 3, 4, 7, 5, 6, 10, 8, 9, 11]⟩, 58⟩, #v[2, 0, 1, 3, 4, 6, 7, 5, 9, 10, 8, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[1, 2, 0, 3, 7, 4, 5, 6, 10, 8, 9, 11]⟩, 58⟩, #v[2, 0, 1, 3, 5, 6, 7, 4, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[58]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 58) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 58) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 58) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 58) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 58) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexRight modelLeaf00Length (i := 58) (by decide)]
  unfold modelSplit01_03
  rw [modelIndexLeft modelLeaf01Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 58 := by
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

end Chunk0062

namespace Chunk0063

def targetRow : Rows := [1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 624]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 58⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[2, 0, 1, 3, 4, 5, 7, 6, 9, 10, 8, 11]⟩, 58⟩, #v[1, 2, 0, 3, 4, 5, 7, 6, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[2, 0, 1, 3, 4, 7, 5, 6, 9, 10, 8, 11]⟩, 58⟩, #v[1, 2, 0, 3, 4, 6, 7, 5, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[2, 0, 1, 3, 7, 4, 5, 6, 9, 10, 8, 11]⟩, 58⟩, #v[1, 2, 0, 3, 5, 6, 7, 4, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[2, 1, 0, 3, 4, 5, 6, 7, 10, 9, 8, 11]⟩, 58⟩, #v[2, 1, 0, 3, 4, 5, 6, 7, 10, 9, 8, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[2, 1, 0, 3, 4, 5, 7, 6, 10, 9, 8, 11]⟩, 58⟩, #v[2, 1, 0, 3, 4, 5, 7, 6, 10, 9, 8, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[2, 1, 0, 3, 4, 7, 5, 6, 10, 9, 8, 11]⟩, 58⟩, #v[2, 1, 0, 3, 4, 6, 7, 5, 10, 9, 8, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[2, 1, 0, 3, 7, 4, 5, 6, 10, 9, 8, 11]⟩, 58⟩, #v[2, 1, 0, 3, 5, 6, 7, 4, 10, 9, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[58]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 58) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 58) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 58) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 58) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 58) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexRight modelLeaf00Length (i := 58) (by decide)]
  unfold modelSplit01_03
  rw [modelIndexLeft modelLeaf01Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 58 := by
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

end Chunk0063

namespace Chunk0064

def targetRow : Rows := [1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 752]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 59⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 59⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 59⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 59⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 59⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[2, 1, 0, 3, 4, 5, 6, 7, 10, 9, 8, 11]⟩, 59⟩, #v[2, 1, 0, 3, 4, 5, 6, 7, 10, 9, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[59]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 59) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 59) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 59) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 59) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 59) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexRight modelLeaf00Length (i := 59) (by decide)]
  unfold modelSplit01_03
  rw [modelIndexLeft modelLeaf01Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 59 := by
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

end Chunk0064

namespace Chunk0065

def targetRow : Rows := [1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1536]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 60⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 60⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 60⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[60]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 60) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 60) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 60) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 60) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 60) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexRight modelLeaf00Length (i := 60) (by decide)]
  unfold modelSplit01_03
  rw [modelIndexLeft modelLeaf01Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 60 := by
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

end Chunk0065

namespace Chunk0066

def targetRow : Rows := [1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1552]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 61⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 61⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 61⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 61⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 61⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 61⟩, #v[0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 2, 1, 3, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 61⟩, #v[0, 2, 1, 3, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 2, 1, 3, 5, 6, 7, 4, 9, 8, 10, 11]⟩, 61⟩, #v[0, 2, 1, 3, 7, 4, 5, 6, 9, 8, 10, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 61⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[2, 0, 1, 3, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 61⟩, #v[1, 2, 0, 3, 5, 4, 6, 7, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[2, 0, 1, 3, 5, 6, 4, 7, 9, 10, 8, 11]⟩, 61⟩, #v[1, 2, 0, 3, 6, 4, 5, 7, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[2, 0, 1, 3, 5, 6, 7, 4, 9, 10, 8, 11]⟩, 61⟩, #v[1, 2, 0, 3, 7, 4, 5, 6, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[61]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 61) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 61) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 61) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 61) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 61) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexRight modelLeaf00Length (i := 61) (by decide)]
  unfold modelSplit01_03
  rw [modelIndexLeft modelLeaf01Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 61 := by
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

end Chunk0066

namespace Chunk0067

def targetRow : Rows := [1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1584]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 62⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 62⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 62⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 62⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 62⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 62⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 62⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 62⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 2, 1, 3, 6, 4, 5, 7, 9, 8, 10, 11]⟩, 62⟩, #v[0, 2, 1, 3, 5, 6, 4, 7, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[0, 2, 1, 3, 4, 6, 7, 5, 9, 8, 10, 11]⟩, 62⟩, #v[0, 2, 1, 3, 4, 7, 5, 6, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 2, 1, 3, 6, 4, 7, 5, 9, 8, 10, 11]⟩, 62⟩, #v[0, 2, 1, 3, 5, 7, 4, 6, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 2, 1, 3, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 62⟩, #v[0, 2, 1, 3, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 62⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[2, 0, 1, 3, 4, 6, 5, 7, 9, 10, 8, 11]⟩, 62⟩, #v[1, 2, 0, 3, 4, 6, 5, 7, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[2, 0, 1, 3, 6, 4, 5, 7, 9, 10, 8, 11]⟩, 62⟩, #v[1, 2, 0, 3, 5, 6, 4, 7, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[2, 0, 1, 3, 4, 6, 7, 5, 9, 10, 8, 11]⟩, 62⟩, #v[1, 2, 0, 3, 4, 7, 5, 6, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[62]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 62) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 62) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 62) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 62) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 62) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexRight modelLeaf00Length (i := 62) (by decide)]
  unfold modelSplit01_03
  rw [modelIndexLeft modelLeaf01Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 62 := by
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

end Chunk0067

namespace Chunk0068

def targetRow : Rows := [1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1584]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[2, 0, 1, 3, 6, 4, 7, 5, 9, 10, 8, 11]⟩, 62⟩, #v[1, 2, 0, 3, 5, 7, 4, 6, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[2, 0, 1, 3, 6, 7, 4, 5, 9, 10, 8, 11]⟩, 62⟩, #v[1, 2, 0, 3, 6, 7, 4, 5, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[62]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 62) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 62) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 62) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 62) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 62) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexRight modelLeaf00Length (i := 62) (by decide)]
  unfold modelSplit01_03
  rw [modelIndexLeft modelLeaf01Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 62 := by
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

end Chunk0068

namespace Chunk0069

def targetRow : Rows := [1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1648]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 63⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 63⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 63⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 1792, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 63⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 63⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 63⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[0, 2, 1, 3, 4, 7, 5, 6, 9, 8, 10, 11]⟩, 63⟩, #v[0, 2, 1, 3, 4, 6, 7, 5, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[0, 2, 1, 3, 7, 4, 5, 6, 9, 8, 10, 11]⟩, 63⟩, #v[0, 2, 1, 3, 5, 6, 7, 4, 9, 8, 10, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 63⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[2, 0, 1, 3, 4, 5, 7, 6, 9, 10, 8, 11]⟩, 63⟩, #v[1, 2, 0, 3, 4, 5, 7, 6, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[2, 0, 1, 3, 4, 7, 5, 6, 9, 10, 8, 11]⟩, 63⟩, #v[1, 2, 0, 3, 4, 6, 7, 5, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[2, 0, 1, 3, 7, 4, 5, 6, 9, 10, 8, 11]⟩, 63⟩, #v[1, 2, 0, 3, 5, 6, 7, 4, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[63]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 63) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 63) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 63) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 63) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 63) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexRight modelLeaf00Length (i := 63) (by decide)]
  unfold modelSplit01_03
  rw [modelIndexLeft modelLeaf01Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 63 := by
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

end Chunk0069

namespace Chunk0070

def targetRow : Rows := [1008, 1520, 3824, 3840, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 1520, 3824, 3840, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 64⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 1520, 3824, 3840, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 64⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[1008, 3568, 1776, 3840, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 64⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1008, 3568, 1776, 3840, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 64⟩, #v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[3056, 1520, 1776, 3840, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 64⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[3056, 1520, 1776, 3840, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[2, 1, 0, 3, 4, 5, 6, 7, 10, 9, 8, 11]⟩, 64⟩, #v[2, 1, 0, 3, 4, 5, 6, 7, 10, 9, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[64]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 64) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 64) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 64) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 64) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 64) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexRight modelLeaf00Length (i := 64) (by decide)]
  unfold modelSplit01_03
  rw [modelIndexRight modelLeaf01Length (i := 32) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 64 := by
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

end Chunk0070

namespace Chunk0071

def targetRow : Rows := [1008, 3312, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1008, 3312, 3888, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 65⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1008, 3312, 3888, 4032, 0, 0, 0, 0, 0, 0, 2048, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 65⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[65]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 65) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 65) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 65) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexLeft modelSplit00_06Length (i := 65) (by decide)]
  unfold modelSplit00_06
  rw [modelIndexLeft modelSplit00_03Length (i := 65) (by decide)]
  unfold modelSplit00_03
  rw [modelIndexRight modelLeaf00Length (i := 65) (by decide)]
  unfold modelSplit01_03
  rw [modelIndexRight modelLeaf01Length (i := 33) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 65 := by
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

end Chunk0071

#print axioms Chunk0048.target_located
#print axioms Chunk0048.route_verified
#print axioms Chunk0049.target_located
#print axioms Chunk0049.route_verified
#print axioms Chunk0050.target_located
#print axioms Chunk0050.route_verified
#print axioms Chunk0051.target_located
#print axioms Chunk0051.route_verified
#print axioms Chunk0052.target_located
#print axioms Chunk0052.route_verified
#print axioms Chunk0053.target_located
#print axioms Chunk0053.route_verified
#print axioms Chunk0054.target_located
#print axioms Chunk0054.route_verified
#print axioms Chunk0055.target_located
#print axioms Chunk0055.route_verified
#print axioms Chunk0056.target_located
#print axioms Chunk0056.route_verified
#print axioms Chunk0057.target_located
#print axioms Chunk0057.route_verified
#print axioms Chunk0058.target_located
#print axioms Chunk0058.route_verified
#print axioms Chunk0059.target_located
#print axioms Chunk0059.route_verified
#print axioms Chunk0060.target_located
#print axioms Chunk0060.route_verified
#print axioms Chunk0061.target_located
#print axioms Chunk0061.route_verified
#print axioms Chunk0062.target_located
#print axioms Chunk0062.route_verified
#print axioms Chunk0063.target_located
#print axioms Chunk0063.route_verified
#print axioms Chunk0064.target_located
#print axioms Chunk0064.route_verified
#print axioms Chunk0065.target_located
#print axioms Chunk0065.route_verified
#print axioms Chunk0066.target_located
#print axioms Chunk0066.route_verified
#print axioms Chunk0067.target_located
#print axioms Chunk0067.route_verified
#print axioms Chunk0068.target_located
#print axioms Chunk0068.route_verified
#print axioms Chunk0069.target_located
#print axioms Chunk0069.route_verified
#print axioms Chunk0070.target_located
#print axioms Chunk0070.route_verified
#print axioms Chunk0071.target_located
#print axioms Chunk0071.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
