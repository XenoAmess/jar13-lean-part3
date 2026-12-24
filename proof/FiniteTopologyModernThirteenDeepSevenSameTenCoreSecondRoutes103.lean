module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk2472

def targetRow : Rows := [2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1560]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1560], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1985⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1576], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1985⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1608], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1985⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1672], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1985⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1800], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 1985⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 2584, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1985⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 2584, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1985⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1560], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1985⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1576], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1985⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1608], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1985⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1672], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1985⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1800], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 1985⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1985]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1985) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 641) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 641) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 321) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 161) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexRight modelLeaf60Length (i := 65) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 33) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1985 := by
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

end Chunk2472

namespace Chunk2473

def targetRow : Rows := [2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1592]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1592], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1986⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1624], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1986⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1640], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1986⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1688], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1986⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1704], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1986⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1736], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1986⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1816], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 1986⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1832], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 1986⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1864], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 1986⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1928], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 1986⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 2616, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1986⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 2616, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1986⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 2616, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1986⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1592], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1986⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1624], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1986⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1640], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1986⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1986]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1986) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 642) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 642) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 322) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 162) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexRight modelLeaf60Length (i := 66) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 34) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1986 := by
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

end Chunk2473

namespace Chunk2474

def targetRow : Rows := [2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1592]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1688], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1986⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1704], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1986⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1736], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1986⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1816], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 1986⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1832], ⟨#v[1, 0, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 1986⟩, #v[1, 0, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1864], ⟨#v[1, 0, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 1986⟩, #v[1, 0, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1928], ⟨#v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 1986⟩, #v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1986]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1986) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 642) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 642) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 322) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 162) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexRight modelLeaf60Length (i := 66) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 34) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1986 := by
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

end Chunk2474

namespace Chunk2475

def targetRow : Rows := [2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1656]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1656], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1987⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1720], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1987⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1752], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1987⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1768], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1987⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1848], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1987⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1880], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 1987⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1896], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 1987⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1944], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1987⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1960], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 1987⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1992], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 1987⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 2680, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1987⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 2680, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1987⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 2680, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1987⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 2680, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1987⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1656], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1987⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1720], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1987⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1987]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1987) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 643) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 643) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 323) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 163) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexRight modelLeaf60Length (i := 67) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 35) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1987 := by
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

end Chunk2475

namespace Chunk2476

def targetRow : Rows := [2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1656]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1752], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1987⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1768], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1987⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1848], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1987⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1880], ⟨#v[1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 1987⟩, #v[1, 0, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1896], ⟨#v[1, 0, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 1987⟩, #v[1, 0, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1944], ⟨#v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1987⟩, #v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1960], ⟨#v[1, 0, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 1987⟩, #v[1, 0, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1992], ⟨#v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 1987⟩, #v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1987]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1987) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 643) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 643) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 323) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 163) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexRight modelLeaf60Length (i := 67) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 35) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1987 := by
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

end Chunk2476

namespace Chunk2477

def targetRow : Rows := [2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1784]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1784], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1988⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1912], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1988⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1976], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1988⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 2008], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 1988⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 2024], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 1988⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 2808, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1988⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 2808, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 1988⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 2808, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 1988⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 2808, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 1988⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 2808, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 1988⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1784], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1988⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1912], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1988⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 1976], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1988⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 2008], ⟨#v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 1988⟩, #v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 8, 2024], ⟨#v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 1988⟩, #v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1988]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1988) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 644) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 644) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 324) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 164) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexRight modelLeaf60Length (i := 68) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 36) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1988 := by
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

end Chunk2477

namespace Chunk2478

def targetRow : Rows := [2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1989⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1989⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 2048, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 9]⟩, 1989⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 0], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1989⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1989]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1989) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 645) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 645) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 325) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 165) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexRight modelLeaf60Length (i := 69) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 37) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1989 := by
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

end Chunk2478

namespace Chunk2479

def targetRow : Rows := [2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1990⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 16], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1990⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 32], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1990⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 64], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 1990⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 128], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 1990⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 256], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]⟩, 1990⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 8, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1990⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 2048, 8, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 9]⟩, 1990⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1990⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1990⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1990⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 1990⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 1990⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 256], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]⟩, 1990⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1990]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1990) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 646) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 646) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 326) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 166) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexRight modelLeaf60Length (i := 70) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 38) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1990 := by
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

end Chunk2479

namespace Chunk2480

def targetRow : Rows := [2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 24], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1991⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 40], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1991⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 48], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1991⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 72], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1991⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 80], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 1991⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 96], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 1991⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 136], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1991⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 144], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 1991⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 160], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 1991⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 192], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 1991⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 264], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 1991⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 272], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 10, 11]⟩, 1991⟩, #v[0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 288], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 10, 11]⟩, 1991⟩, #v[0, 1, 2, 5, 8, 3, 4, 6, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 320], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 10, 11]⟩, 1991⟩, #v[0, 1, 2, 6, 8, 3, 4, 5, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 384], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 10, 11]⟩, 1991⟩, #v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 10, 11]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 24, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1991⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1991]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1991) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 647) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 647) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 327) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 167) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexRight modelLeaf60Length (i := 71) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 39) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1991 := by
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

end Chunk2480

namespace Chunk2481

def targetRow : Rows := [2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 24]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 2048, 24, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 9]⟩, 1991⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 24], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1991⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 40], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1991⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 48], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1991⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 72], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1991⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 80], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 1991⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 96], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 1991⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 136], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1991⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 144], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 1991⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 160], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 1991⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 192], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 1991⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 264], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 1991⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 272], ⟨#v[1, 0, 2, 5, 3, 6, 7, 8, 4, 9, 10, 11]⟩, 1991⟩, #v[1, 0, 2, 4, 8, 3, 5, 6, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 288], ⟨#v[1, 0, 2, 5, 6, 3, 7, 8, 4, 9, 10, 11]⟩, 1991⟩, #v[1, 0, 2, 5, 8, 3, 4, 6, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 320], ⟨#v[1, 0, 2, 5, 6, 7, 3, 8, 4, 9, 10, 11]⟩, 1991⟩, #v[1, 0, 2, 6, 8, 3, 4, 5, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 384], ⟨#v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 10, 11]⟩, 1991⟩, #v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1991]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1991) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 647) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 647) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 327) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 167) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexRight modelLeaf60Length (i := 71) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 39) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1991 := by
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

end Chunk2481

namespace Chunk2482

def targetRow : Rows := [2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 56], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1992⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 88], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1992⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 104], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1992⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 112], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 1992⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1992⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 168], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1992⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 176], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 1992⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 200], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1992⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 208], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 1992⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 224], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 1992⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 280], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 1992⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 296], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 1992⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 304], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 10, 11]⟩, 1992⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 328], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 1992⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 336], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 10, 11]⟩, 1992⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 352], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 10, 11]⟩, 1992⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1992]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1992) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 648) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 648) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 328) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 168) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexRight modelLeaf60Length (i := 72) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 40) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1992 := by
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

end Chunk2482

namespace Chunk2483

def targetRow : Rows := [2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 392], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 1992⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 400], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 10, 11]⟩, 1992⟩, #v[0, 1, 2, 4, 7, 8, 3, 5, 6, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 416], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 10, 11]⟩, 1992⟩, #v[0, 1, 2, 5, 7, 8, 3, 4, 6, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 448], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11]⟩, 1992⟩, #v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 56, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1992⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 2048, 56, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 9]⟩, 1992⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 56], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1992⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 88], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1992⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 104], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1992⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 112], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 1992⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 152], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1992⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 168], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1992⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 176], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 1992⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 200], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1992⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 208], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 1992⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 224], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 1992⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1992]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1992) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 648) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 648) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 328) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 168) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexRight modelLeaf60Length (i := 72) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 40) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1992 := by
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

end Chunk2483

namespace Chunk2484

def targetRow : Rows := [2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 56]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 280], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 1992⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 296], ⟨#v[1, 0, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 1992⟩, #v[1, 0, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 304], ⟨#v[1, 0, 2, 6, 3, 4, 7, 8, 5, 9, 10, 11]⟩, 1992⟩, #v[1, 0, 2, 4, 5, 8, 3, 6, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 328], ⟨#v[1, 0, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 1992⟩, #v[1, 0, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 336], ⟨#v[1, 0, 2, 6, 3, 7, 4, 8, 5, 9, 10, 11]⟩, 1992⟩, #v[1, 0, 2, 4, 6, 8, 3, 5, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 352], ⟨#v[1, 0, 2, 6, 7, 3, 4, 8, 5, 9, 10, 11]⟩, 1992⟩, #v[1, 0, 2, 5, 6, 8, 3, 4, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 392], ⟨#v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 1992⟩, #v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 400], ⟨#v[1, 0, 2, 6, 3, 7, 8, 4, 5, 9, 10, 11]⟩, 1992⟩, #v[1, 0, 2, 4, 7, 8, 3, 5, 6, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 416], ⟨#v[1, 0, 2, 6, 7, 3, 8, 4, 5, 9, 10, 11]⟩, 1992⟩, #v[1, 0, 2, 5, 7, 8, 3, 4, 6, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 448], ⟨#v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11]⟩, 1992⟩, #v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1992]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1992) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 648) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 648) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 328) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 168) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexRight modelLeaf60Length (i := 72) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 40) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1992 := by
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

end Chunk2484

namespace Chunk2485

def targetRow : Rows := [2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1993⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1993⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1993⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 232], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1993⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 240], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 1993⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 312], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1993⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 344], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 1993⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 360], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 1993⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 368], ⟨#v[0, 1, 2, 7, 3, 4, 5, 8, 6, 9, 10, 11]⟩, 1993⟩, #v[0, 1, 2, 4, 5, 6, 8, 3, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 408], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1993⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 424], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 1993⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 432], ⟨#v[0, 1, 2, 7, 3, 4, 8, 5, 6, 9, 10, 11]⟩, 1993⟩, #v[0, 1, 2, 4, 5, 7, 8, 3, 6, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 456], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 1993⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 464], ⟨#v[0, 1, 2, 7, 3, 8, 4, 5, 6, 9, 10, 11]⟩, 1993⟩, #v[0, 1, 2, 4, 6, 7, 8, 3, 5, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 480], ⟨#v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 10, 11]⟩, 1993⟩, #v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 10, 11]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 120, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1993⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1993]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1993) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 649) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 649) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 329) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 169) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexRight modelLeaf60Length (i := 73) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 41) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1993 := by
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

end Chunk2485

namespace Chunk2486

def targetRow : Rows := [2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 2048, 120, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 9]⟩, 1993⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 120], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1993⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 184], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1993⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 216], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1993⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 232], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1993⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 240], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 1993⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 312], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1993⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 344], ⟨#v[1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 1993⟩, #v[1, 0, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 360], ⟨#v[1, 0, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 1993⟩, #v[1, 0, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 368], ⟨#v[1, 0, 2, 7, 3, 4, 5, 8, 6, 9, 10, 11]⟩, 1993⟩, #v[1, 0, 2, 4, 5, 6, 8, 3, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 408], ⟨#v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1993⟩, #v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 424], ⟨#v[1, 0, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 1993⟩, #v[1, 0, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 432], ⟨#v[1, 0, 2, 7, 3, 4, 8, 5, 6, 9, 10, 11]⟩, 1993⟩, #v[1, 0, 2, 4, 5, 7, 8, 3, 6, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 456], ⟨#v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 1993⟩, #v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 464], ⟨#v[1, 0, 2, 7, 3, 8, 4, 5, 6, 9, 10, 11]⟩, 1993⟩, #v[1, 0, 2, 4, 6, 7, 8, 3, 5, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 480], ⟨#v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 10, 11]⟩, 1993⟩, #v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1993]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1993) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 649) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 649) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 329) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 169) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexRight modelLeaf60Length (i := 73) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 41) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1993 := by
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

end Chunk2486

namespace Chunk2487

def targetRow : Rows := [2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1994⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1994⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 440], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1994⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 472], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 1994⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 488], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 1994⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 496], ⟨#v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11]⟩, 1994⟩, #v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 248, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1994⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 2048, 248, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 9]⟩, 1994⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 248], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1994⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 376], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1994⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 440], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1994⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 472], ⟨#v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 1994⟩, #v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 488], ⟨#v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 1994⟩, #v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 496], ⟨#v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11]⟩, 1994⟩, #v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1994]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1994) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 650) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 650) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 330) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 170) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexRight modelLeaf60Length (i := 74) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 42) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1994 := by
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

end Chunk2487

namespace Chunk2488

def targetRow : Rows := [2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 504]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1995⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 504, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1995⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 2048, 504, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 9]⟩, 1995⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 504], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1995⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1995]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1995) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 651) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 651) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 331) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 171) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexRight modelLeaf60Length (i := 75) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 43) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1995 := by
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

end Chunk2488

namespace Chunk2489

def targetRow : Rows := [2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1996⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1996⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1996⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1996]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1996) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 652) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 652) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 332) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 172) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexRight modelLeaf60Length (i := 76) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 44) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1996 := by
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

end Chunk2489

namespace Chunk2490

def targetRow : Rows := [2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 520]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1997⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1997⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1997⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 1997⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 640], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 1997⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 768], ⟨#v[0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]⟩, 1997⟩, #v[0, 1, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 520, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1997⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1997⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 528], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 1997⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 544], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 1997⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 576], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 1997⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 640], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 1997⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 768], ⟨#v[1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]⟩, 1997⟩, #v[1, 0, 2, 8, 3, 4, 5, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1997]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1997) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 653) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 653) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 333) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 173) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexRight modelLeaf60Length (i := 77) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 45) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1997 := by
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

end Chunk2490

namespace Chunk2491

def targetRow : Rows := [2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 536]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1998⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1998⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 560], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1998⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1998⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 592], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 1998⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 608], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 1998⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1998⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 656], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 1998⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 672], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 1998⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 704], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 1998⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 776], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 1998⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 784], ⟨#v[0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 10, 11]⟩, 1998⟩, #v[0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 800], ⟨#v[0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 10, 11]⟩, 1998⟩, #v[0, 1, 2, 5, 8, 3, 4, 6, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 832], ⟨#v[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 10, 11]⟩, 1998⟩, #v[0, 1, 2, 6, 8, 3, 4, 5, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 896], ⟨#v[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 10, 11]⟩, 1998⟩, #v[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 10, 11]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 536, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1998⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1998]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1998) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 654) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 654) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 334) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 174) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexRight modelLeaf60Length (i := 78) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 46) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1998 := by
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

end Chunk2491

namespace Chunk2492

def targetRow : Rows := [2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 536]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1998⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 552], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1998⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 560], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 1998⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 584], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1998⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 592], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 1998⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 608], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 1998⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 648], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1998⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 656], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 1998⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 672], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 1998⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 1998⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 776], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 1998⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 784], ⟨#v[1, 0, 2, 5, 3, 6, 7, 8, 4, 9, 10, 11]⟩, 1998⟩, #v[1, 0, 2, 4, 8, 3, 5, 6, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 800], ⟨#v[1, 0, 2, 5, 6, 3, 7, 8, 4, 9, 10, 11]⟩, 1998⟩, #v[1, 0, 2, 5, 8, 3, 4, 6, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 832], ⟨#v[1, 0, 2, 5, 6, 7, 3, 8, 4, 9, 10, 11]⟩, 1998⟩, #v[1, 0, 2, 6, 8, 3, 4, 5, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 896], ⟨#v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 10, 11]⟩, 1998⟩, #v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1998]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1998) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 654) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 654) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 334) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 174) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexRight modelLeaf60Length (i := 78) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 46) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1998 := by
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

end Chunk2492

namespace Chunk2493

def targetRow : Rows := [2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 568]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1999⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1999⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1999⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 624], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 1999⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1999⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 680], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1999⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 688], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 1999⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 712], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1999⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 720], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 1999⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 736], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 1999⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 792], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 1999⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 808], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 1999⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 816], ⟨#v[0, 1, 2, 6, 3, 4, 7, 8, 5, 9, 10, 11]⟩, 1999⟩, #v[0, 1, 2, 4, 5, 8, 3, 6, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 840], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 1999⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 848], ⟨#v[0, 1, 2, 6, 3, 7, 4, 8, 5, 9, 10, 11]⟩, 1999⟩, #v[0, 1, 2, 4, 6, 8, 3, 5, 7, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 864], ⟨#v[0, 1, 2, 6, 7, 3, 4, 8, 5, 9, 10, 11]⟩, 1999⟩, #v[0, 1, 2, 5, 6, 8, 3, 4, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1999]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1999) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 655) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 655) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 335) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 175) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexRight modelLeaf60Length (i := 79) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 47) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1999 := by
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

end Chunk2493

namespace Chunk2494

def targetRow : Rows := [2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 568]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 904], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 1999⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 912], ⟨#v[0, 1, 2, 6, 3, 7, 8, 4, 5, 9, 10, 11]⟩, 1999⟩, #v[0, 1, 2, 4, 7, 8, 3, 5, 6, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 928], ⟨#v[0, 1, 2, 6, 7, 3, 8, 4, 5, 9, 10, 11]⟩, 1999⟩, #v[0, 1, 2, 5, 7, 8, 3, 4, 6, 9, 10, 11]), (⟨[2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 960], ⟨#v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11]⟩, 1999⟩, #v[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11]), (⟨[3064, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 568, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 1999⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 568], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1999⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 600], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1999⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 616], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1999⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 624], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 1999⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 664], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1999⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 680], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1999⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 688], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 1999⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 712], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1999⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 720], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 1999⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 736], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 1999⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 792], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 1999⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1999]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1999) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 655) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 655) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 335) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 175) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexRight modelLeaf60Length (i := 79) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 47) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1999 := by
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

end Chunk2494

namespace Chunk2495

def targetRow : Rows := [2040, 4088, 504, 0, 0, 0, 0, 0, 0, 0, 512, 568]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 808], ⟨#v[1, 0, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 1999⟩, #v[1, 0, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 816], ⟨#v[1, 0, 2, 6, 3, 4, 7, 8, 5, 9, 10, 11]⟩, 1999⟩, #v[1, 0, 2, 4, 5, 8, 3, 6, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 840], ⟨#v[1, 0, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 1999⟩, #v[1, 0, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 848], ⟨#v[1, 0, 2, 6, 3, 7, 4, 8, 5, 9, 10, 11]⟩, 1999⟩, #v[1, 0, 2, 4, 6, 8, 3, 5, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 864], ⟨#v[1, 0, 2, 6, 7, 3, 4, 8, 5, 9, 10, 11]⟩, 1999⟩, #v[1, 0, 2, 5, 6, 8, 3, 4, 7, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 904], ⟨#v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 1999⟩, #v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 912], ⟨#v[1, 0, 2, 6, 3, 7, 8, 4, 5, 9, 10, 11]⟩, 1999⟩, #v[1, 0, 2, 4, 7, 8, 3, 5, 6, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 928], ⟨#v[1, 0, 2, 6, 7, 3, 8, 4, 5, 9, 10, 11]⟩, 1999⟩, #v[1, 0, 2, 5, 7, 8, 3, 4, 6, 9, 10, 11]), (⟨[4088, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 512, 960], ⟨#v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11]⟩, 1999⟩, #v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1999]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 1999) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexLeft modelSplit42_63Length (i := 655) (by decide)]
  unfold modelSplit42_63
  rw [modelIndexRight modelSplit42_52Length (i := 655) (by decide)]
  unfold modelSplit52_63
  rw [modelIndexRight modelSplit52_57Length (i := 335) (by decide)]
  unfold modelSplit57_63
  rw [modelIndexRight modelSplit57_60Length (i := 175) (by decide)]
  unfold modelSplit60_63
  rw [modelIndexRight modelLeaf60Length (i := 79) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 47) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1999 := by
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

end Chunk2495

#print axioms Chunk2472.target_located
#print axioms Chunk2472.route_verified
#print axioms Chunk2473.target_located
#print axioms Chunk2473.route_verified
#print axioms Chunk2474.target_located
#print axioms Chunk2474.route_verified
#print axioms Chunk2475.target_located
#print axioms Chunk2475.route_verified
#print axioms Chunk2476.target_located
#print axioms Chunk2476.route_verified
#print axioms Chunk2477.target_located
#print axioms Chunk2477.route_verified
#print axioms Chunk2478.target_located
#print axioms Chunk2478.route_verified
#print axioms Chunk2479.target_located
#print axioms Chunk2479.route_verified
#print axioms Chunk2480.target_located
#print axioms Chunk2480.route_verified
#print axioms Chunk2481.target_located
#print axioms Chunk2481.route_verified
#print axioms Chunk2482.target_located
#print axioms Chunk2482.route_verified
#print axioms Chunk2483.target_located
#print axioms Chunk2483.route_verified
#print axioms Chunk2484.target_located
#print axioms Chunk2484.route_verified
#print axioms Chunk2485.target_located
#print axioms Chunk2485.route_verified
#print axioms Chunk2486.target_located
#print axioms Chunk2486.route_verified
#print axioms Chunk2487.target_located
#print axioms Chunk2487.route_verified
#print axioms Chunk2488.target_located
#print axioms Chunk2488.route_verified
#print axioms Chunk2489.target_located
#print axioms Chunk2489.route_verified
#print axioms Chunk2490.target_located
#print axioms Chunk2490.route_verified
#print axioms Chunk2491.target_located
#print axioms Chunk2491.route_verified
#print axioms Chunk2492.target_located
#print axioms Chunk2492.route_verified
#print axioms Chunk2493.target_located
#print axioms Chunk2493.route_verified
#print axioms Chunk2494.target_located
#print axioms Chunk2494.route_verified
#print axioms Chunk2495.target_located
#print axioms Chunk2495.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
