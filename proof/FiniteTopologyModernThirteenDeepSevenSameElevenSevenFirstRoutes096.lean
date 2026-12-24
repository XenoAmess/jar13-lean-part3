module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk2304

def targetRow : Rows := [2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 496]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2078⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2078⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 2078⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2078⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2078⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 2078⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2078]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2078) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 414) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 414) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 414) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 222) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexRight modelSplit61_63Length (i := 126) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexRight modelLeaf63Length (i := 62) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2078 := by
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

end Chunk2304

namespace Chunk2305

def targetRow : Rows := [2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 768]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2079⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2079⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 2079⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2079⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2079⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 2079⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2079]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2079) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 415) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 415) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 415) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 223) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexRight modelSplit61_63Length (i := 127) (by decide)]
  unfold modelSplit63_65
  rw [modelIndexRight modelLeaf63Length (i := 63) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2079 := by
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

end Chunk2305

namespace Chunk2306

def targetRow : Rows := [2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 784]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2080⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2080⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2080⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 2080⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 2080⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 2080⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2080⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2080⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2080⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 2080⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 2080⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 2080⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2080]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2080) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 416) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 416) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 0) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexLeft modelSplit65_68Length (i := 0) (by decide)]
  unfold modelSplit65_68
  rw [modelIndexLeft modelLeaf65Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2080 := by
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

end Chunk2306

namespace Chunk2307

def targetRow : Rows := [2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 816]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2081⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2081⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 2081⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2081⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2081⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 2081⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2081]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2081) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 417) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 417) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 1) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexLeft modelSplit65_68Length (i := 1) (by decide)]
  unfold modelSplit65_68
  rw [modelIndexLeft modelLeaf65Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2081 := by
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

end Chunk2307

namespace Chunk2308

def targetRow : Rows := [2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 832]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2082⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2082⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2082⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 2082⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 2082⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 10, 8, 9, 11]⟩, 2082⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 9, 10, 8, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2082⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2082⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2082⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 2082⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 2082⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 10, 8, 9, 11]⟩, 2082⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2082]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2082) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 418) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 418) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 2) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexLeft modelSplit65_68Length (i := 2) (by decide)]
  unfold modelSplit65_68
  rw [modelIndexLeft modelLeaf65Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2082 := by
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

end Chunk2308

namespace Chunk2309

def targetRow : Rows := [2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 848]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2083⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2083⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2083⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 2083⟩, #v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2083⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 2083⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 2083⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 1, 2, 3, 5, 4, 7, 6, 8, 10, 9, 11]⟩, 2083⟩, #v[0, 1, 2, 3, 5, 4, 7, 6, 8, 10, 9, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 2083⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 2083⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 10, 8, 9, 11]⟩, 2083⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 9, 10, 8, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 1, 2, 3, 5, 4, 7, 6, 10, 8, 9, 11]⟩, 2083⟩, #v[0, 1, 2, 3, 5, 4, 7, 6, 9, 10, 8, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2083⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2083⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2083⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[1, 0, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 2083⟩, #v[1, 0, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2083]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2083) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 419) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 419) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 3) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexLeft modelSplit65_68Length (i := 3) (by decide)]
  unfold modelSplit65_68
  rw [modelIndexLeft modelLeaf65Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2083 := by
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

end Chunk2309

namespace Chunk2310

def targetRow : Rows := [2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 848]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2083⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 2083⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 2083⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[1, 0, 2, 3, 5, 4, 7, 6, 8, 10, 9, 11]⟩, 2083⟩, #v[1, 0, 2, 3, 5, 4, 7, 6, 8, 10, 9, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 2083⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 2083⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 10, 8, 9, 11]⟩, 2083⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 9, 10, 8, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[1, 0, 2, 3, 5, 4, 7, 6, 10, 8, 9, 11]⟩, 2083⟩, #v[1, 0, 2, 3, 5, 4, 7, 6, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2083]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2083) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 419) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 419) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 3) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexLeft modelSplit65_68Length (i := 3) (by decide)]
  unfold modelSplit65_68
  rw [modelIndexLeft modelLeaf65Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2083 := by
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

end Chunk2310

namespace Chunk2311

def targetRow : Rows := [2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 880]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2084⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2084⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2084⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 2084⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 2084⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 10, 8, 9, 11]⟩, 2084⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 9, 10, 8, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2084⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2084⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2084⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 2084⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 2084⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 10, 8, 9, 11]⟩, 2084⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2084]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2084) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 420) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 420) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 4) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexLeft modelSplit65_68Length (i := 4) (by decide)]
  unfold modelSplit65_68
  rw [modelIndexLeft modelLeaf65Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2084 := by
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

end Chunk2311

namespace Chunk2312

def targetRow : Rows := [2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 960]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2085⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2085⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 2085⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2085⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2085⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 2085⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2085]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2085) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 421) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 421) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 5) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexLeft modelSplit65_68Length (i := 5) (by decide)]
  unfold modelSplit65_68
  rw [modelIndexLeft modelLeaf65Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2085 := by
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

end Chunk2312

namespace Chunk2313

def targetRow : Rows := [2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 976]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2086⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2086⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2086⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 2086⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 2086⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 2086⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2086⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2086⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2086⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 2086⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 2086⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 2086⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2086]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2086) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 422) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 422) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 6) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexLeft modelSplit65_68Length (i := 6) (by decide)]
  unfold modelSplit65_68
  rw [modelIndexLeft modelLeaf65Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2086 := by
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

end Chunk2313

namespace Chunk2314

def targetRow : Rows := [2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1008]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1008], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2087⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2087⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1776], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 2087⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1008], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2087⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2087⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1776], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 2087⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2087]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2087) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 423) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 423) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 7) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexLeft modelSplit65_68Length (i := 7) (by decide)]
  unfold modelSplit65_68
  rw [modelIndexLeft modelLeaf65Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2087 := by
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

end Chunk2314

namespace Chunk2315

def targetRow : Rows := [2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1792]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2088⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2088⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2088]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2088) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 424) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 424) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 8) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexLeft modelSplit65_68Length (i := 8) (by decide)]
  unfold modelSplit65_68
  rw [modelIndexLeft modelLeaf65Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2088 := by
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

end Chunk2315

namespace Chunk2316

def targetRow : Rows := [2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1808]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2089⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2089⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2089⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2089⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2089]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2089) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 425) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 425) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 9) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexLeft modelSplit65_68Length (i := 9) (by decide)]
  unfold modelSplit65_68
  rw [modelIndexLeft modelLeaf65Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2089 := by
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

end Chunk2316

namespace Chunk2317

def targetRow : Rows := [2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1840]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2090⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2090⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2090]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2090) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 426) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 426) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 10) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexLeft modelSplit65_68Length (i := 10) (by decide)]
  unfold modelSplit65_68
  rw [modelIndexLeft modelLeaf65Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2090 := by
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

end Chunk2317

namespace Chunk2318

def targetRow : Rows := [2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1856]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2091⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2091⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2091⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2091⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2091]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2091) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 427) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 427) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 11) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexLeft modelSplit65_68Length (i := 11) (by decide)]
  unfold modelSplit65_68
  rw [modelIndexLeft modelLeaf65Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2091 := by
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

end Chunk2318

namespace Chunk2319

def targetRow : Rows := [2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1872]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2092⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2092⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1936], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2092⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 2092⟩, #v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2092⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2092⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1936], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2092⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[1, 0, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 2092⟩, #v[1, 0, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2092]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2092) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 428) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 428) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 12) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexLeft modelSplit65_68Length (i := 12) (by decide)]
  unfold modelSplit65_68
  rw [modelIndexLeft modelLeaf65Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2092 := by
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

end Chunk2319

namespace Chunk2320

def targetRow : Rows := [2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1904]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1904], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2093⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1968], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2093⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1904], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2093⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1968], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2093⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2093]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2093) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 429) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 429) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 13) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexLeft modelSplit65_68Length (i := 13) (by decide)]
  unfold modelSplit65_68
  rw [modelIndexLeft modelLeaf65Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2093 := by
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

end Chunk2320

namespace Chunk2321

def targetRow : Rows := [2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1984]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2094⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2094⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2094]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2094) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 430) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 430) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 14) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexLeft modelSplit65_68Length (i := 14) (by decide)]
  unfold modelSplit65_68
  rw [modelIndexLeft modelLeaf65Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2094 := by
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

end Chunk2321

namespace Chunk2322

def targetRow : Rows := [2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 2000]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 2000], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2095⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 2016], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2095⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 2000], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2095⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 2016], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2095⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2095]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2095) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 431) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 431) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 15) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexLeft modelSplit65_68Length (i := 15) (by decide)]
  unfold modelSplit65_68
  rw [modelIndexLeft modelLeaf65Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2095 := by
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

end Chunk2322

namespace Chunk2323

def targetRow : Rows := [2032, 4080, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2096⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2096⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2096]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2096) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 432) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 432) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 16) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexLeft modelSplit65_68Length (i := 16) (by decide)]
  unfold modelSplit65_68
  rw [modelIndexLeft modelLeaf65Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2096 := by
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

end Chunk2323

namespace Chunk2324

def targetRow : Rows := [2032, 4080, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2097⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2097⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2097⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2097⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2097]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2097) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 433) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 433) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 17) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexLeft modelSplit65_68Length (i := 17) (by decide)]
  unfold modelSplit65_68
  rw [modelIndexLeft modelLeaf65Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2097 := by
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

end Chunk2324

namespace Chunk2325

def targetRow : Rows := [2032, 4080, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2098⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2098⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2098]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2098) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 434) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 434) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 18) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexLeft modelSplit65_68Length (i := 18) (by decide)]
  unfold modelSplit65_68
  rw [modelIndexLeft modelLeaf65Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2098 := by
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

end Chunk2325

namespace Chunk2326

def targetRow : Rows := [2032, 4080, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2099⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2099⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2099]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2099) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 435) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 435) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 19) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexLeft modelSplit65_68Length (i := 19) (by decide)]
  unfold modelSplit65_68
  rw [modelIndexLeft modelLeaf65Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2099 := by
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

end Chunk2326

namespace Chunk2327

def targetRow : Rows := [2032, 4080, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 80]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2100⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2100⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2100⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2100⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2100]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2100) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 436) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 436) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 20) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexLeft modelSplit65_68Length (i := 20) (by decide)]
  unfold modelSplit65_68
  rw [modelIndexLeft modelLeaf65Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2100 := by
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

end Chunk2327

#print axioms Chunk2304.target_located
#print axioms Chunk2304.route_verified
#print axioms Chunk2305.target_located
#print axioms Chunk2305.route_verified
#print axioms Chunk2306.target_located
#print axioms Chunk2306.route_verified
#print axioms Chunk2307.target_located
#print axioms Chunk2307.route_verified
#print axioms Chunk2308.target_located
#print axioms Chunk2308.route_verified
#print axioms Chunk2309.target_located
#print axioms Chunk2309.route_verified
#print axioms Chunk2310.target_located
#print axioms Chunk2310.route_verified
#print axioms Chunk2311.target_located
#print axioms Chunk2311.route_verified
#print axioms Chunk2312.target_located
#print axioms Chunk2312.route_verified
#print axioms Chunk2313.target_located
#print axioms Chunk2313.route_verified
#print axioms Chunk2314.target_located
#print axioms Chunk2314.route_verified
#print axioms Chunk2315.target_located
#print axioms Chunk2315.route_verified
#print axioms Chunk2316.target_located
#print axioms Chunk2316.route_verified
#print axioms Chunk2317.target_located
#print axioms Chunk2317.route_verified
#print axioms Chunk2318.target_located
#print axioms Chunk2318.route_verified
#print axioms Chunk2319.target_located
#print axioms Chunk2319.route_verified
#print axioms Chunk2320.target_located
#print axioms Chunk2320.route_verified
#print axioms Chunk2321.target_located
#print axioms Chunk2321.route_verified
#print axioms Chunk2322.target_located
#print axioms Chunk2322.route_verified
#print axioms Chunk2323.target_located
#print axioms Chunk2323.route_verified
#print axioms Chunk2324.target_located
#print axioms Chunk2324.route_verified
#print axioms Chunk2325.target_located
#print axioms Chunk2325.route_verified
#print axioms Chunk2326.target_located
#print axioms Chunk2326.route_verified
#print axioms Chunk2327.target_located
#print axioms Chunk2327.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
