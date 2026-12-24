module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk2184

def targetRow : Rows := [2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1965⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1965⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1965]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1965) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 301) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 301) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 301) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 109) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 13) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1965 := by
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

end Chunk2184

namespace Chunk2185

def targetRow : Rows := [2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1966⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1966⟩, #v[0, 1, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1966⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 0, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1966⟩, #v[1, 0, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1966]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1966) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 302) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 302) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 302) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 110) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 14) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1966 := by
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

end Chunk2185

namespace Chunk2186

def targetRow : Rows := [2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1967⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 1, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1967⟩, #v[0, 1, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1967⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[1, 0, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1967⟩, #v[1, 0, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1967]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1967) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 303) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 303) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 303) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 111) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 15) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1967 := by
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

end Chunk2186

namespace Chunk2187

def targetRow : Rows := [2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 96]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1968⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1968⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1968]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1968) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 304) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 304) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 304) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 112) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 16) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1968 := by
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

end Chunk2187

namespace Chunk2188

def targetRow : Rows := [2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1969⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1969⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1969]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1969) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 305) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 305) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 305) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 113) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 17) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1969 := by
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

end Chunk2188

namespace Chunk2189

def targetRow : Rows := [2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1970⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1970⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1970⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1970⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1970⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1970⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1970⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1970⟩, #v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1970]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1970) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 306) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 306) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 306) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 114) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 18) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1970 := by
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

end Chunk2189

namespace Chunk2190

def targetRow : Rows := [2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 144]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1971⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1971⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1971⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1971⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1971⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1971⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1971⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1971⟩, #v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1971]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1971) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 307) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 307) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 307) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 115) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 19) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1971 := by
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

end Chunk2190

namespace Chunk2191

def targetRow : Rows := [2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 160]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1972⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 1, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1972⟩, #v[0, 1, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1972⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 1, 3, 2, 4, 6, 5, 8, 7, 9, 10, 11]⟩, 1972⟩, #v[0, 1, 3, 2, 4, 6, 5, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1972⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 1, 3, 2, 4, 6, 5, 8, 9, 7, 10, 11]⟩, 1972⟩, #v[0, 1, 3, 2, 4, 6, 5, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1972⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 1, 3, 2, 4, 6, 5, 8, 9, 10, 7, 11]⟩, 1972⟩, #v[0, 1, 3, 2, 4, 6, 5, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1972⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[1, 0, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1972⟩, #v[1, 0, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1972⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[1, 0, 3, 2, 4, 6, 5, 8, 7, 9, 10, 11]⟩, 1972⟩, #v[1, 0, 3, 2, 4, 6, 5, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1972⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[1, 0, 3, 2, 4, 6, 5, 8, 9, 7, 10, 11]⟩, 1972⟩, #v[1, 0, 3, 2, 4, 6, 5, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1972⟩, #v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[1, 0, 3, 2, 4, 6, 5, 8, 9, 10, 7, 11]⟩, 1972⟩, #v[1, 0, 3, 2, 4, 6, 5, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1972]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1972) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 308) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 308) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 308) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 116) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 20) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1972 := by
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

end Chunk2191

namespace Chunk2192

def targetRow : Rows := [2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 176]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1973⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[0, 1, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1973⟩, #v[0, 1, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1973⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[0, 1, 3, 2, 4, 6, 5, 8, 7, 9, 10, 11]⟩, 1973⟩, #v[0, 1, 3, 2, 4, 6, 5, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1973⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[0, 1, 3, 2, 4, 6, 5, 8, 9, 7, 10, 11]⟩, 1973⟩, #v[0, 1, 3, 2, 4, 6, 5, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1973⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[0, 1, 3, 2, 4, 6, 5, 8, 9, 10, 7, 11]⟩, 1973⟩, #v[0, 1, 3, 2, 4, 6, 5, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1973⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[1, 0, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1973⟩, #v[1, 0, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1973⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[1, 0, 3, 2, 4, 6, 5, 8, 7, 9, 10, 11]⟩, 1973⟩, #v[1, 0, 3, 2, 4, 6, 5, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1973⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[1, 0, 3, 2, 4, 6, 5, 8, 9, 7, 10, 11]⟩, 1973⟩, #v[1, 0, 3, 2, 4, 6, 5, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1973⟩, #v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[1, 0, 3, 2, 4, 6, 5, 8, 9, 10, 7, 11]⟩, 1973⟩, #v[1, 0, 3, 2, 4, 6, 5, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1973]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1973) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 309) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 309) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 309) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 117) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 21) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1973 := by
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

end Chunk2192

namespace Chunk2193

def targetRow : Rows := [2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 224]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1974⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1974⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1974⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1974⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1974⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1974⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1974⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1974⟩, #v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1974]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1974) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 310) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 310) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 310) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 118) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 22) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1974 := by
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

end Chunk2193

namespace Chunk2194

def targetRow : Rows := [2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1975⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1975⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1975⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1975⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1975⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1975⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1975⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1975⟩, #v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1975]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1975) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 311) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 311) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 311) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 119) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 23) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1975 := by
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

end Chunk2194

namespace Chunk2195

def targetRow : Rows := [2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 384]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1976⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1976⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1976⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1976⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1976⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1976⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1976⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1976⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1976⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1976⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1976⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1976⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1976]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1976) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 312) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 312) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 312) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 120) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 24) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1976 := by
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

end Chunk2195

namespace Chunk2196

def targetRow : Rows := [2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 400]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1977⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1977⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1977⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1977⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1977⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1977⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1977⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1977⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1977⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1977⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1977⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1977⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1977]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1977) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 313) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 313) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 313) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 121) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 25) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1977 := by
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

end Chunk2196

namespace Chunk2197

def targetRow : Rows := [2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 416]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1978⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 1, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1978⟩, #v[0, 1, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1978⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 1, 3, 2, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 1978⟩, #v[0, 1, 3, 2, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1978⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 1, 3, 2, 4, 6, 5, 9, 7, 8, 10, 11]⟩, 1978⟩, #v[0, 1, 3, 2, 4, 6, 5, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1978⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 1, 3, 2, 4, 6, 5, 7, 9, 10, 8, 11]⟩, 1978⟩, #v[0, 1, 3, 2, 4, 6, 5, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1978⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 1, 3, 2, 4, 6, 5, 9, 7, 10, 8, 11]⟩, 1978⟩, #v[0, 1, 3, 2, 4, 6, 5, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1978⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 3, 2, 4, 6, 5, 9, 10, 7, 8, 11]⟩, 1978⟩, #v[0, 1, 3, 2, 4, 6, 5, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1978⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[1, 0, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1978⟩, #v[1, 0, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1978⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[1, 0, 3, 2, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 1978⟩, #v[1, 0, 3, 2, 4, 6, 5, 7, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1978]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1978) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 314) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 314) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 314) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 122) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 26) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1978 := by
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

end Chunk2197

namespace Chunk2198

def targetRow : Rows := [2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 416]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1978⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[1, 0, 3, 2, 4, 6, 5, 9, 7, 8, 10, 11]⟩, 1978⟩, #v[1, 0, 3, 2, 4, 6, 5, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1978⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[1, 0, 3, 2, 4, 6, 5, 7, 9, 10, 8, 11]⟩, 1978⟩, #v[1, 0, 3, 2, 4, 6, 5, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1978⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[1, 0, 3, 2, 4, 6, 5, 9, 7, 10, 8, 11]⟩, 1978⟩, #v[1, 0, 3, 2, 4, 6, 5, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1978⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[1, 0, 3, 2, 4, 6, 5, 9, 10, 7, 8, 11]⟩, 1978⟩, #v[1, 0, 3, 2, 4, 6, 5, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1978]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1978) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 314) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 314) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 314) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 122) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 26) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1978 := by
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

end Chunk2198

namespace Chunk2199

def targetRow : Rows := [2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 432]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1979⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[0, 1, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1979⟩, #v[0, 1, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1979⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[0, 1, 3, 2, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 1979⟩, #v[0, 1, 3, 2, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1979⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[0, 1, 3, 2, 4, 6, 5, 9, 7, 8, 10, 11]⟩, 1979⟩, #v[0, 1, 3, 2, 4, 6, 5, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1979⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[0, 1, 3, 2, 4, 6, 5, 7, 9, 10, 8, 11]⟩, 1979⟩, #v[0, 1, 3, 2, 4, 6, 5, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1979⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[0, 1, 3, 2, 4, 6, 5, 9, 7, 10, 8, 11]⟩, 1979⟩, #v[0, 1, 3, 2, 4, 6, 5, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1979⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[0, 1, 3, 2, 4, 6, 5, 9, 10, 7, 8, 11]⟩, 1979⟩, #v[0, 1, 3, 2, 4, 6, 5, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1979⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[1, 0, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1979⟩, #v[1, 0, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1979⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[1, 0, 3, 2, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 1979⟩, #v[1, 0, 3, 2, 4, 6, 5, 7, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1979]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1979) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 315) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 315) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 315) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 123) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 27) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1979 := by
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

end Chunk2199

namespace Chunk2200

def targetRow : Rows := [2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 432]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1979⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[1, 0, 3, 2, 4, 6, 5, 9, 7, 8, 10, 11]⟩, 1979⟩, #v[1, 0, 3, 2, 4, 6, 5, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1979⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[1, 0, 3, 2, 4, 6, 5, 7, 9, 10, 8, 11]⟩, 1979⟩, #v[1, 0, 3, 2, 4, 6, 5, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1979⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[1, 0, 3, 2, 4, 6, 5, 9, 7, 10, 8, 11]⟩, 1979⟩, #v[1, 0, 3, 2, 4, 6, 5, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1979⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[1, 0, 3, 2, 4, 6, 5, 9, 10, 7, 8, 11]⟩, 1979⟩, #v[1, 0, 3, 2, 4, 6, 5, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1979]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1979) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 315) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 315) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 315) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 123) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 27) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1979 := by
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

end Chunk2200

namespace Chunk2201

def targetRow : Rows := [2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 480]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1980⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1980⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1980⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1980⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1980⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1980⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1980⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1980⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1980⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1980⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1980⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1980⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1980]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1980) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 316) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 316) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 316) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 124) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 28) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1980 := by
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

end Chunk2201

namespace Chunk2202

def targetRow : Rows := [2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 496]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1981⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1981⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1981⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1981⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1981⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1981⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1981⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1981⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1981⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1981⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1981⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1981⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1981]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1981) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 317) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 317) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 317) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 125) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 29) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1981 := by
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

end Chunk2202

namespace Chunk2203

def targetRow : Rows := [2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 896]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1982⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1982⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1982⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1982⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1982⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1982⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1982⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1982⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1982]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1982) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 318) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 318) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 318) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 126) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 30) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1982 := by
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

end Chunk2203

namespace Chunk2204

def targetRow : Rows := [2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 912]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1983⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1983⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1983⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1983⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1983⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1983⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1983⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1983⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1983]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1983) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 319) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 319) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 319) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 127) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 31) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1983 := by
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

end Chunk2204

namespace Chunk2205

def targetRow : Rows := [2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 928]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1984⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 1, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1984⟩, #v[0, 1, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1984⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 3, 2, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 1984⟩, #v[0, 1, 3, 2, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1984⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 1, 3, 2, 4, 6, 5, 7, 10, 8, 9, 11]⟩, 1984⟩, #v[0, 1, 3, 2, 4, 6, 5, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1984⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 1, 3, 2, 4, 6, 5, 10, 7, 8, 9, 11]⟩, 1984⟩, #v[0, 1, 3, 2, 4, 6, 5, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1984⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[1, 0, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1984⟩, #v[1, 0, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1984⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[1, 0, 3, 2, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 1984⟩, #v[1, 0, 3, 2, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1984⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[1, 0, 3, 2, 4, 6, 5, 7, 10, 8, 9, 11]⟩, 1984⟩, #v[1, 0, 3, 2, 4, 6, 5, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1984⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[1, 0, 3, 2, 4, 6, 5, 10, 7, 8, 9, 11]⟩, 1984⟩, #v[1, 0, 3, 2, 4, 6, 5, 8, 9, 10, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1984]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1984) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 320) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 320) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 320) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 128) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 32) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 32) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1984 := by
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

end Chunk2205

namespace Chunk2206

def targetRow : Rows := [2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 944]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1985⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[0, 1, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1985⟩, #v[0, 1, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1985⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[0, 1, 3, 2, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 1985⟩, #v[0, 1, 3, 2, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1985⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[0, 1, 3, 2, 4, 6, 5, 7, 10, 8, 9, 11]⟩, 1985⟩, #v[0, 1, 3, 2, 4, 6, 5, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1985⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[0, 1, 3, 2, 4, 6, 5, 10, 7, 8, 9, 11]⟩, 1985⟩, #v[0, 1, 3, 2, 4, 6, 5, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1985⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[1, 0, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1985⟩, #v[1, 0, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1985⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[1, 0, 3, 2, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 1985⟩, #v[1, 0, 3, 2, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1985⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[1, 0, 3, 2, 4, 6, 5, 7, 10, 8, 9, 11]⟩, 1985⟩, #v[1, 0, 3, 2, 4, 6, 5, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1985⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[1, 0, 3, 2, 4, 6, 5, 10, 7, 8, 9, 11]⟩, 1985⟩, #v[1, 0, 3, 2, 4, 6, 5, 8, 9, 10, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1985]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1985) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 321) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 321) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 321) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 129) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 33) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 33) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1985 := by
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

end Chunk2206

namespace Chunk2207

def targetRow : Rows := [2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 992]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1986⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1986⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1986⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1986⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1986⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1986⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1986⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1986⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1986]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1986) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 322) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 322) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 322) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 130) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 34) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexRight modelLeaf61Length (i := 34) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1986 := by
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

end Chunk2207

#print axioms Chunk2184.target_located
#print axioms Chunk2184.route_verified
#print axioms Chunk2185.target_located
#print axioms Chunk2185.route_verified
#print axioms Chunk2186.target_located
#print axioms Chunk2186.route_verified
#print axioms Chunk2187.target_located
#print axioms Chunk2187.route_verified
#print axioms Chunk2188.target_located
#print axioms Chunk2188.route_verified
#print axioms Chunk2189.target_located
#print axioms Chunk2189.route_verified
#print axioms Chunk2190.target_located
#print axioms Chunk2190.route_verified
#print axioms Chunk2191.target_located
#print axioms Chunk2191.route_verified
#print axioms Chunk2192.target_located
#print axioms Chunk2192.route_verified
#print axioms Chunk2193.target_located
#print axioms Chunk2193.route_verified
#print axioms Chunk2194.target_located
#print axioms Chunk2194.route_verified
#print axioms Chunk2195.target_located
#print axioms Chunk2195.route_verified
#print axioms Chunk2196.target_located
#print axioms Chunk2196.route_verified
#print axioms Chunk2197.target_located
#print axioms Chunk2197.route_verified
#print axioms Chunk2198.target_located
#print axioms Chunk2198.route_verified
#print axioms Chunk2199.target_located
#print axioms Chunk2199.route_verified
#print axioms Chunk2200.target_located
#print axioms Chunk2200.route_verified
#print axioms Chunk2201.target_located
#print axioms Chunk2201.route_verified
#print axioms Chunk2202.target_located
#print axioms Chunk2202.route_verified
#print axioms Chunk2203.target_located
#print axioms Chunk2203.route_verified
#print axioms Chunk2204.target_located
#print axioms Chunk2204.route_verified
#print axioms Chunk2205.target_located
#print axioms Chunk2205.route_verified
#print axioms Chunk2206.target_located
#print axioms Chunk2206.route_verified
#print axioms Chunk2207.target_located
#print axioms Chunk2207.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
