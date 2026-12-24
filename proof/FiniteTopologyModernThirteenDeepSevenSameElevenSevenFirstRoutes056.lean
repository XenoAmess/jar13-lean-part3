module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk1344

def targetRow : Rows := [2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1231⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1231⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1231⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1231]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1231) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1231) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 399) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 399) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 207) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 111) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 47) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1231 := by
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

end Chunk1344

namespace Chunk1345

def targetRow : Rows := [2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1232⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1232⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1232⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1232⟩, #v[0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1232⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[2, 0, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1232⟩, #v[1, 2, 0, 3, 5, 4, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1232]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1232) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1232) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 400) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 400) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 208) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 112) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 48) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1232 := by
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

end Chunk1345

namespace Chunk1346

def targetRow : Rows := [2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1233⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1233⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1233⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1233]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1233) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1233) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 401) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 401) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 209) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 113) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 49) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1233 := by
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

end Chunk1346

namespace Chunk1347

def targetRow : Rows := [2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1234⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1234⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1234⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 1234⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 1234⟩, #v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1234⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1234⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 2, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1234⟩, #v[0, 2, 1, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 2, 1, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 1234⟩, #v[0, 2, 1, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 2, 1, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 1234⟩, #v[0, 2, 1, 3, 4, 5, 10, 6, 7, 8, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1234⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[2, 0, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1234⟩, #v[1, 2, 0, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1234⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 1234⟩, #v[1, 2, 0, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 1234⟩, #v[1, 2, 0, 3, 4, 5, 10, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1234]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1234) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1234) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 402) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 402) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 210) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 114) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 50) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1234 := by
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

end Chunk1347

namespace Chunk1348

def targetRow : Rows := [2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 80]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1235⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1235⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1235⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 1235⟩, #v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1235⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 1, 2, 3, 5, 4, 7, 8, 6, 9, 10, 11]⟩, 1235⟩, #v[0, 1, 2, 3, 5, 4, 8, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 1235⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 1, 2, 3, 5, 4, 7, 8, 9, 6, 10, 11]⟩, 1235⟩, #v[0, 1, 2, 3, 5, 4, 9, 6, 7, 8, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 1235⟩, #v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 1, 2, 3, 5, 4, 7, 8, 9, 10, 6, 11]⟩, 1235⟩, #v[0, 1, 2, 3, 5, 4, 10, 6, 7, 8, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1235⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1235⟩, #v[0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1235⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 1235⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[0, 2, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1235⟩, #v[0, 2, 1, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 2, 1, 3, 5, 4, 7, 8, 6, 9, 10, 11]⟩, 1235⟩, #v[0, 2, 1, 3, 5, 4, 8, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1235]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1235) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1235) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 403) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 403) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 211) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 115) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 51) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1235 := by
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

end Chunk1348

namespace Chunk1349

def targetRow : Rows := [2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 80]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 2, 1, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 1235⟩, #v[0, 2, 1, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 2, 1, 3, 5, 4, 7, 8, 9, 6, 10, 11]⟩, 1235⟩, #v[0, 2, 1, 3, 5, 4, 9, 6, 7, 8, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 2, 1, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 1235⟩, #v[0, 2, 1, 3, 4, 5, 10, 6, 7, 8, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 2, 1, 3, 5, 4, 7, 8, 9, 10, 6, 11]⟩, 1235⟩, #v[0, 2, 1, 3, 5, 4, 10, 6, 7, 8, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1235⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[2, 0, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1235⟩, #v[1, 2, 0, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[2, 0, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1235⟩, #v[1, 2, 0, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[2, 0, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 1235⟩, #v[1, 2, 0, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1235⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[2, 0, 1, 3, 5, 4, 7, 8, 6, 9, 10, 11]⟩, 1235⟩, #v[1, 2, 0, 3, 5, 4, 8, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 1235⟩, #v[1, 2, 0, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[2, 0, 1, 3, 5, 4, 7, 8, 9, 6, 10, 11]⟩, 1235⟩, #v[1, 2, 0, 3, 5, 4, 9, 6, 7, 8, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 1235⟩, #v[1, 2, 0, 3, 4, 5, 10, 6, 7, 8, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[2, 0, 1, 3, 5, 4, 7, 8, 9, 10, 6, 11]⟩, 1235⟩, #v[1, 2, 0, 3, 5, 4, 10, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1235]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1235) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1235) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 403) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 403) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 211) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 115) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 51) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1235 := by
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

end Chunk1349

namespace Chunk1350

def targetRow : Rows := [2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1236⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1236⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1236⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 1236⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 1236⟩, #v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1236⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1236⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[0, 2, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1236⟩, #v[0, 2, 1, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[0, 2, 1, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 1236⟩, #v[0, 2, 1, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[0, 2, 1, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 1236⟩, #v[0, 2, 1, 3, 4, 5, 10, 6, 7, 8, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1236⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[2, 0, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1236⟩, #v[1, 2, 0, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1236⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 1236⟩, #v[1, 2, 0, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 1236⟩, #v[1, 2, 0, 3, 4, 5, 10, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1236]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1236) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1236) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 404) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 404) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 212) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 116) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 52) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1236 := by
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

end Chunk1350

namespace Chunk1351

def targetRow : Rows := [2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 192]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1237⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1237⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1237⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1237⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 1237⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 1237⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1237⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7, 11]⟩, 1237⟩, #v[0, 1, 2, 3, 4, 5, 7, 10, 6, 8, 9, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7, 11]⟩, 1237⟩, #v[0, 1, 2, 3, 4, 5, 8, 10, 6, 7, 9, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11]⟩, 1237⟩, #v[0, 1, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1237⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1237⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 2, 1, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1237⟩, #v[0, 2, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1237⟩, #v[0, 2, 1, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 2, 1, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 1237⟩, #v[0, 2, 1, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 1237⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1237]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1237) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1237) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 405) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 405) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 213) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 117) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 53) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1237 := by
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

end Chunk1351

namespace Chunk1352

def targetRow : Rows := [2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 192]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1237⟩, #v[0, 2, 1, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 2, 1, 3, 4, 5, 8, 6, 9, 10, 7, 11]⟩, 1237⟩, #v[0, 2, 1, 3, 4, 5, 7, 10, 6, 8, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 10, 7, 11]⟩, 1237⟩, #v[0, 2, 1, 3, 4, 5, 8, 10, 6, 7, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 10, 6, 7, 11]⟩, 1237⟩, #v[0, 2, 1, 3, 4, 5, 9, 10, 6, 7, 8, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1237⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1237⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[2, 0, 1, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1237⟩, #v[1, 2, 0, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1237⟩, #v[1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[2, 0, 1, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 1237⟩, #v[1, 2, 0, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[2, 0, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 1237⟩, #v[1, 2, 0, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1237⟩, #v[1, 2, 0, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[2, 0, 1, 3, 4, 5, 8, 6, 9, 10, 7, 11]⟩, 1237⟩, #v[1, 2, 0, 3, 4, 5, 7, 10, 6, 8, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[2, 0, 1, 3, 4, 5, 8, 9, 6, 10, 7, 11]⟩, 1237⟩, #v[1, 2, 0, 3, 4, 5, 8, 10, 6, 7, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[2, 0, 1, 3, 4, 5, 8, 9, 10, 6, 7, 11]⟩, 1237⟩, #v[1, 2, 0, 3, 4, 5, 9, 10, 6, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1237]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1237) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1237) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 405) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 405) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 213) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 117) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 53) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1237 := by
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

end Chunk1352

namespace Chunk1353

def targetRow : Rows := [2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 208]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1238⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1238⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1238⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11]⟩, 1238⟩, #v[0, 1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1238⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 1, 2, 3, 5, 4, 8, 6, 7, 9, 10, 11]⟩, 1238⟩, #v[0, 1, 2, 3, 5, 4, 7, 8, 6, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1238⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[0, 1, 2, 3, 5, 4, 6, 8, 9, 7, 10, 11]⟩, 1238⟩, #v[0, 1, 2, 3, 5, 4, 6, 9, 7, 8, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 1238⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 1, 2, 3, 5, 4, 8, 6, 9, 7, 10, 11]⟩, 1238⟩, #v[0, 1, 2, 3, 5, 4, 7, 9, 6, 8, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 1238⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 1, 2, 3, 5, 4, 8, 9, 6, 7, 10, 11]⟩, 1238⟩, #v[0, 1, 2, 3, 5, 4, 8, 9, 6, 7, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1238⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[0, 1, 2, 3, 5, 4, 6, 8, 9, 10, 7, 11]⟩, 1238⟩, #v[0, 1, 2, 3, 5, 4, 6, 10, 7, 8, 9, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7, 11]⟩, 1238⟩, #v[0, 1, 2, 3, 4, 5, 7, 10, 6, 8, 9, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 1, 2, 3, 5, 4, 8, 6, 9, 10, 7, 11]⟩, 1238⟩, #v[0, 1, 2, 3, 5, 4, 7, 10, 6, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1238]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1238) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1238) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 406) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 406) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 214) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 118) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 54) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1238 := by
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

end Chunk1353

namespace Chunk1354

def targetRow : Rows := [2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 208]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7, 11]⟩, 1238⟩, #v[0, 1, 2, 3, 4, 5, 8, 10, 6, 7, 9, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 1, 2, 3, 5, 4, 8, 9, 6, 10, 7, 11]⟩, 1238⟩, #v[0, 1, 2, 3, 5, 4, 8, 10, 6, 7, 9, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11]⟩, 1238⟩, #v[0, 1, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 2, 3, 5, 4, 8, 9, 10, 6, 7, 11]⟩, 1238⟩, #v[0, 1, 2, 3, 5, 4, 9, 10, 6, 7, 8, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1238⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1238⟩, #v[0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1238⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 2, 1, 3, 5, 4, 6, 8, 7, 9, 10, 11]⟩, 1238⟩, #v[0, 2, 1, 3, 5, 4, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[0, 2, 1, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1238⟩, #v[0, 2, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 2, 1, 3, 5, 4, 8, 6, 7, 9, 10, 11]⟩, 1238⟩, #v[0, 2, 1, 3, 5, 4, 7, 8, 6, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1238⟩, #v[0, 2, 1, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[0, 2, 1, 3, 5, 4, 6, 8, 9, 7, 10, 11]⟩, 1238⟩, #v[0, 2, 1, 3, 5, 4, 6, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[0, 2, 1, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 1238⟩, #v[0, 2, 1, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 2, 1, 3, 5, 4, 8, 6, 9, 7, 10, 11]⟩, 1238⟩, #v[0, 2, 1, 3, 5, 4, 7, 9, 6, 8, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 1238⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 2, 1, 3, 5, 4, 8, 9, 6, 7, 10, 11]⟩, 1238⟩, #v[0, 2, 1, 3, 5, 4, 8, 9, 6, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1238]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1238) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1238) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 406) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 406) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 214) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 118) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 54) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1238 := by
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

end Chunk1354

namespace Chunk1355

def targetRow : Rows := [2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 208]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1238⟩, #v[0, 2, 1, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[0, 2, 1, 3, 5, 4, 6, 8, 9, 10, 7, 11]⟩, 1238⟩, #v[0, 2, 1, 3, 5, 4, 6, 10, 7, 8, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[0, 2, 1, 3, 4, 5, 8, 6, 9, 10, 7, 11]⟩, 1238⟩, #v[0, 2, 1, 3, 4, 5, 7, 10, 6, 8, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 2, 1, 3, 5, 4, 8, 6, 9, 10, 7, 11]⟩, 1238⟩, #v[0, 2, 1, 3, 5, 4, 7, 10, 6, 8, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 10, 7, 11]⟩, 1238⟩, #v[0, 2, 1, 3, 4, 5, 8, 10, 6, 7, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 2, 1, 3, 5, 4, 8, 9, 6, 10, 7, 11]⟩, 1238⟩, #v[0, 2, 1, 3, 5, 4, 8, 10, 6, 7, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 10, 6, 7, 11]⟩, 1238⟩, #v[0, 2, 1, 3, 4, 5, 9, 10, 6, 7, 8, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 2, 1, 3, 5, 4, 8, 9, 10, 6, 7, 11]⟩, 1238⟩, #v[0, 2, 1, 3, 5, 4, 9, 10, 6, 7, 8, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1238⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[2, 0, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1238⟩, #v[1, 2, 0, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1238⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[2, 0, 1, 3, 5, 4, 6, 8, 7, 9, 10, 11]⟩, 1238⟩, #v[1, 2, 0, 3, 5, 4, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[2, 0, 1, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1238⟩, #v[1, 2, 0, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[2, 0, 1, 3, 5, 4, 8, 6, 7, 9, 10, 11]⟩, 1238⟩, #v[1, 2, 0, 3, 5, 4, 7, 8, 6, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1238⟩, #v[1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[2, 0, 1, 3, 5, 4, 6, 8, 9, 7, 10, 11]⟩, 1238⟩, #v[1, 2, 0, 3, 5, 4, 6, 9, 7, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1238]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1238) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1238) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 406) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 406) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 214) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 118) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 54) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1238 := by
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

end Chunk1355

namespace Chunk1356

def targetRow : Rows := [2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 208]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[2, 0, 1, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 1238⟩, #v[1, 2, 0, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[2, 0, 1, 3, 5, 4, 8, 6, 9, 7, 10, 11]⟩, 1238⟩, #v[1, 2, 0, 3, 5, 4, 7, 9, 6, 8, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[2, 0, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 1238⟩, #v[1, 2, 0, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[2, 0, 1, 3, 5, 4, 8, 9, 6, 7, 10, 11]⟩, 1238⟩, #v[1, 2, 0, 3, 5, 4, 8, 9, 6, 7, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1238⟩, #v[1, 2, 0, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[2, 0, 1, 3, 5, 4, 6, 8, 9, 10, 7, 11]⟩, 1238⟩, #v[1, 2, 0, 3, 5, 4, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[2, 0, 1, 3, 4, 5, 8, 6, 9, 10, 7, 11]⟩, 1238⟩, #v[1, 2, 0, 3, 4, 5, 7, 10, 6, 8, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[2, 0, 1, 3, 5, 4, 8, 6, 9, 10, 7, 11]⟩, 1238⟩, #v[1, 2, 0, 3, 5, 4, 7, 10, 6, 8, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[2, 0, 1, 3, 4, 5, 8, 9, 6, 10, 7, 11]⟩, 1238⟩, #v[1, 2, 0, 3, 4, 5, 8, 10, 6, 7, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[2, 0, 1, 3, 5, 4, 8, 9, 6, 10, 7, 11]⟩, 1238⟩, #v[1, 2, 0, 3, 5, 4, 8, 10, 6, 7, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[2, 0, 1, 3, 4, 5, 8, 9, 10, 6, 7, 11]⟩, 1238⟩, #v[1, 2, 0, 3, 4, 5, 9, 10, 6, 7, 8, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[2, 0, 1, 3, 5, 4, 8, 9, 10, 6, 7, 11]⟩, 1238⟩, #v[1, 2, 0, 3, 5, 4, 9, 10, 6, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1238]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1238) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1238) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 406) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 406) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 214) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 118) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 54) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1238 := by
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

end Chunk1356

namespace Chunk1357

def targetRow : Rows := [2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1239⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1239⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1239⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1239⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 1239⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 1239⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1239⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7, 11]⟩, 1239⟩, #v[0, 1, 2, 3, 4, 5, 7, 10, 6, 8, 9, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7, 11]⟩, 1239⟩, #v[0, 1, 2, 3, 4, 5, 8, 10, 6, 7, 9, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11]⟩, 1239⟩, #v[0, 1, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1239⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1239⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[0, 2, 1, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1239⟩, #v[0, 2, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1239⟩, #v[0, 2, 1, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[0, 2, 1, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 1239⟩, #v[0, 2, 1, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 1239⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1239]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1239) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1239) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 407) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 407) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 215) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 119) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 55) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1239 := by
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

end Chunk1357

namespace Chunk1358

def targetRow : Rows := [2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1239⟩, #v[0, 2, 1, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[0, 2, 1, 3, 4, 5, 8, 6, 9, 10, 7, 11]⟩, 1239⟩, #v[0, 2, 1, 3, 4, 5, 7, 10, 6, 8, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 6, 10, 7, 11]⟩, 1239⟩, #v[0, 2, 1, 3, 4, 5, 8, 10, 6, 7, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 2, 1, 3, 4, 5, 8, 9, 10, 6, 7, 11]⟩, 1239⟩, #v[0, 2, 1, 3, 4, 5, 9, 10, 6, 7, 8, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1239⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1239⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[2, 0, 1, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1239⟩, #v[1, 2, 0, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1239⟩, #v[1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[2, 0, 1, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 1239⟩, #v[1, 2, 0, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[2, 0, 1, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 1239⟩, #v[1, 2, 0, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1239⟩, #v[1, 2, 0, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[2, 0, 1, 3, 4, 5, 8, 6, 9, 10, 7, 11]⟩, 1239⟩, #v[1, 2, 0, 3, 4, 5, 7, 10, 6, 8, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[2, 0, 1, 3, 4, 5, 8, 9, 6, 10, 7, 11]⟩, 1239⟩, #v[1, 2, 0, 3, 4, 5, 8, 10, 6, 7, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[2, 0, 1, 3, 4, 5, 8, 9, 10, 6, 7, 11]⟩, 1239⟩, #v[1, 2, 0, 3, 4, 5, 9, 10, 6, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1239]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1239) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1239) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 407) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 407) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 215) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 119) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 55) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1239 := by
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

end Chunk1358

namespace Chunk1359

def targetRow : Rows := [2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 448]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1240⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1240⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1240⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 1240⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1240⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1240⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 10, 8, 11]⟩, 1240⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 10, 6, 9, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1240⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 10, 7, 8, 11]⟩, 1240⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 10, 6, 8, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11]⟩, 1240⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1240⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1240⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1240⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 2, 1, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 1240⟩, #v[0, 2, 1, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1240⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1240⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 10, 7, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1240]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1240) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1240) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 408) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 408) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 216) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 120) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 56) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1240 := by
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

end Chunk1359

namespace Chunk1360

def targetRow : Rows := [2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 448]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 2, 1, 3, 4, 5, 9, 6, 7, 10, 8, 11]⟩, 1240⟩, #v[0, 2, 1, 3, 4, 5, 7, 8, 10, 6, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1240⟩, #v[0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 2, 1, 3, 4, 5, 9, 6, 10, 7, 8, 11]⟩, 1240⟩, #v[0, 2, 1, 3, 4, 5, 7, 9, 10, 6, 8, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 2, 1, 3, 4, 5, 9, 10, 6, 7, 8, 11]⟩, 1240⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 10, 6, 7, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1240⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1240⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1240⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[2, 0, 1, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 1240⟩, #v[1, 2, 0, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1240⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1240⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[2, 0, 1, 3, 4, 5, 9, 6, 7, 10, 8, 11]⟩, 1240⟩, #v[1, 2, 0, 3, 4, 5, 7, 8, 10, 6, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1240⟩, #v[1, 2, 0, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[2, 0, 1, 3, 4, 5, 9, 6, 10, 7, 8, 11]⟩, 1240⟩, #v[1, 2, 0, 3, 4, 5, 7, 9, 10, 6, 8, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[2, 0, 1, 3, 4, 5, 9, 10, 6, 7, 8, 11]⟩, 1240⟩, #v[1, 2, 0, 3, 4, 5, 8, 9, 10, 6, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1240]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1240) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1240) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 408) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 408) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 216) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 120) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 56) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1240 := by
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

end Chunk1360

namespace Chunk1361

def targetRow : Rows := [2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 464]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1241⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1241⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1241⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 1241⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1241⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 1, 2, 3, 5, 4, 6, 9, 7, 8, 10, 11]⟩, 1241⟩, #v[0, 1, 2, 3, 5, 4, 6, 8, 9, 7, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 1241⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 1, 2, 3, 5, 4, 9, 6, 7, 8, 10, 11]⟩, 1241⟩, #v[0, 1, 2, 3, 5, 4, 7, 8, 9, 6, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1241⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 1241⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1241⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 1, 2, 3, 5, 4, 6, 9, 7, 10, 8, 11]⟩, 1241⟩, #v[0, 1, 2, 3, 5, 4, 6, 8, 10, 7, 9, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 10, 8, 11]⟩, 1241⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 10, 6, 9, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 1, 2, 3, 5, 4, 9, 6, 7, 10, 8, 11]⟩, 1241⟩, #v[0, 1, 2, 3, 5, 4, 7, 8, 10, 6, 9, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1241⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 1, 2, 3, 5, 4, 6, 9, 10, 7, 8, 11]⟩, 1241⟩, #v[0, 1, 2, 3, 5, 4, 6, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1241]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1241) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1241) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 409) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 409) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 217) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 121) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 57) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1241 := by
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

end Chunk1361

namespace Chunk1362

def targetRow : Rows := [2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 464]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 10, 7, 8, 11]⟩, 1241⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 10, 6, 8, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 1, 2, 3, 5, 4, 9, 6, 10, 7, 8, 11]⟩, 1241⟩, #v[0, 1, 2, 3, 5, 4, 7, 9, 10, 6, 8, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[0, 1, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11]⟩, 1241⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 1, 2, 3, 5, 4, 9, 10, 6, 7, 8, 11]⟩, 1241⟩, #v[0, 1, 2, 3, 5, 4, 8, 9, 10, 6, 7, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1241⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1241⟩, #v[0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1241⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 1241⟩, #v[0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1241⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 2, 1, 3, 5, 4, 6, 9, 7, 8, 10, 11]⟩, 1241⟩, #v[0, 2, 1, 3, 5, 4, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[0, 2, 1, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 1241⟩, #v[0, 2, 1, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 2, 1, 3, 5, 4, 9, 6, 7, 8, 10, 11]⟩, 1241⟩, #v[0, 2, 1, 3, 5, 4, 7, 8, 9, 6, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1241⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 2, 1, 3, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 1241⟩, #v[0, 2, 1, 3, 5, 4, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1241⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 2, 1, 3, 5, 4, 6, 9, 7, 10, 8, 11]⟩, 1241⟩, #v[0, 2, 1, 3, 5, 4, 6, 8, 10, 7, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1241]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1241) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1241) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 409) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 409) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 217) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 121) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 57) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1241 := by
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

end Chunk1362

namespace Chunk1363

def targetRow : Rows := [2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 464]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[0, 2, 1, 3, 4, 5, 9, 6, 7, 10, 8, 11]⟩, 1241⟩, #v[0, 2, 1, 3, 4, 5, 7, 8, 10, 6, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 2, 1, 3, 5, 4, 9, 6, 7, 10, 8, 11]⟩, 1241⟩, #v[0, 2, 1, 3, 5, 4, 7, 8, 10, 6, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1241⟩, #v[0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 2, 1, 3, 5, 4, 6, 9, 10, 7, 8, 11]⟩, 1241⟩, #v[0, 2, 1, 3, 5, 4, 6, 9, 10, 7, 8, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[0, 2, 1, 3, 4, 5, 9, 6, 10, 7, 8, 11]⟩, 1241⟩, #v[0, 2, 1, 3, 4, 5, 7, 9, 10, 6, 8, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 2, 1, 3, 5, 4, 9, 6, 10, 7, 8, 11]⟩, 1241⟩, #v[0, 2, 1, 3, 5, 4, 7, 9, 10, 6, 8, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[0, 2, 1, 3, 4, 5, 9, 10, 6, 7, 8, 11]⟩, 1241⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 10, 6, 7, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 2, 1, 3, 5, 4, 9, 10, 6, 7, 8, 11]⟩, 1241⟩, #v[0, 2, 1, 3, 5, 4, 8, 9, 10, 6, 7, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1241⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[2, 0, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1241⟩, #v[1, 2, 0, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1241⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[2, 0, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 1241⟩, #v[1, 2, 0, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1241⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[2, 0, 1, 3, 5, 4, 6, 9, 7, 8, 10, 11]⟩, 1241⟩, #v[1, 2, 0, 3, 5, 4, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[2, 0, 1, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 1241⟩, #v[1, 2, 0, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[2, 0, 1, 3, 5, 4, 9, 6, 7, 8, 10, 11]⟩, 1241⟩, #v[1, 2, 0, 3, 5, 4, 7, 8, 9, 6, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1241]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1241) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1241) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 409) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 409) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 217) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 121) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 57) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1241 := by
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

end Chunk1363

namespace Chunk1364

def targetRow : Rows := [2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 464]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1241⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[2, 0, 1, 3, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 1241⟩, #v[1, 2, 0, 3, 5, 4, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1241⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[2, 0, 1, 3, 5, 4, 6, 9, 7, 10, 8, 11]⟩, 1241⟩, #v[1, 2, 0, 3, 5, 4, 6, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[2, 0, 1, 3, 4, 5, 9, 6, 7, 10, 8, 11]⟩, 1241⟩, #v[1, 2, 0, 3, 4, 5, 7, 8, 10, 6, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[2, 0, 1, 3, 5, 4, 9, 6, 7, 10, 8, 11]⟩, 1241⟩, #v[1, 2, 0, 3, 5, 4, 7, 8, 10, 6, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1241⟩, #v[1, 2, 0, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[2, 0, 1, 3, 5, 4, 6, 9, 10, 7, 8, 11]⟩, 1241⟩, #v[1, 2, 0, 3, 5, 4, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[2, 0, 1, 3, 4, 5, 9, 6, 10, 7, 8, 11]⟩, 1241⟩, #v[1, 2, 0, 3, 4, 5, 7, 9, 10, 6, 8, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[2, 0, 1, 3, 5, 4, 9, 6, 10, 7, 8, 11]⟩, 1241⟩, #v[1, 2, 0, 3, 5, 4, 7, 9, 10, 6, 8, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[2, 0, 1, 3, 4, 5, 9, 10, 6, 7, 8, 11]⟩, 1241⟩, #v[1, 2, 0, 3, 4, 5, 8, 9, 10, 6, 7, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[2, 0, 1, 3, 5, 4, 9, 10, 6, 7, 8, 11]⟩, 1241⟩, #v[1, 2, 0, 3, 5, 4, 8, 9, 10, 6, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1241]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1241) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1241) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 409) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 409) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 217) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 121) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 57) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1241 := by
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

end Chunk1364

namespace Chunk1365

def targetRow : Rows := [2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 496]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1242⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1242⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1242⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 1242⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1242⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1242⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 10, 8, 11]⟩, 1242⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 10, 6, 9, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1242⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 10, 7, 8, 11]⟩, 1242⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 10, 6, 8, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[0, 1, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11]⟩, 1242⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1242⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1242⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1242⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[0, 2, 1, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 1242⟩, #v[0, 2, 1, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1242⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1242⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 10, 7, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1242]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1242) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1242) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 410) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 410) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 218) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 122) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 58) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1242 := by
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

end Chunk1365

namespace Chunk1366

def targetRow : Rows := [2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 496]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[0, 2, 1, 3, 4, 5, 9, 6, 7, 10, 8, 11]⟩, 1242⟩, #v[0, 2, 1, 3, 4, 5, 7, 8, 10, 6, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1242⟩, #v[0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[0, 2, 1, 3, 4, 5, 9, 6, 10, 7, 8, 11]⟩, 1242⟩, #v[0, 2, 1, 3, 4, 5, 7, 9, 10, 6, 8, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[0, 2, 1, 3, 4, 5, 9, 10, 6, 7, 8, 11]⟩, 1242⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 10, 6, 7, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1242⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1242⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1242⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[2, 0, 1, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 1242⟩, #v[1, 2, 0, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1242⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1242⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[2, 0, 1, 3, 4, 5, 9, 6, 7, 10, 8, 11]⟩, 1242⟩, #v[1, 2, 0, 3, 4, 5, 7, 8, 10, 6, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1242⟩, #v[1, 2, 0, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[2, 0, 1, 3, 4, 5, 9, 6, 10, 7, 8, 11]⟩, 1242⟩, #v[1, 2, 0, 3, 4, 5, 7, 9, 10, 6, 8, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[2, 0, 1, 3, 4, 5, 9, 10, 6, 7, 8, 11]⟩, 1242⟩, #v[1, 2, 0, 3, 4, 5, 8, 9, 10, 6, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1242]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1242) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1242) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 410) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 410) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 218) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 122) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 58) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1242 := by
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

end Chunk1366

namespace Chunk1367

def targetRow : Rows := [2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 960]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1243⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1243⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1243⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1243⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[2032, 2032, 4080, 1984, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩, 1243⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1243⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1243⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1243⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 2, 1, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1243⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[2032, 4080, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 2, 1, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩, 1243⟩, #v[0, 2, 1, 3, 4, 5, 7, 8, 9, 10, 6, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1243⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1243⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1243⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[2, 0, 1, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1243⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[2, 0, 1, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩, 1243⟩, #v[1, 2, 0, 3, 4, 5, 7, 8, 9, 10, 6, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1243]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1243) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1243) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexLeft modelSplit26_39Length (i := 411) (by decide)]
  unfold modelSplit26_39
  rw [modelIndexRight modelSplit26_32Length (i := 411) (by decide)]
  unfold modelSplit32_39
  rw [modelIndexRight modelSplit32_35Length (i := 219) (by decide)]
  unfold modelSplit35_39
  rw [modelIndexRight modelSplit35_37Length (i := 123) (by decide)]
  unfold modelSplit37_39
  rw [modelIndexRight modelLeaf37Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1243 := by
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

end Chunk1367

#print axioms Chunk1344.target_located
#print axioms Chunk1344.route_verified
#print axioms Chunk1345.target_located
#print axioms Chunk1345.route_verified
#print axioms Chunk1346.target_located
#print axioms Chunk1346.route_verified
#print axioms Chunk1347.target_located
#print axioms Chunk1347.route_verified
#print axioms Chunk1348.target_located
#print axioms Chunk1348.route_verified
#print axioms Chunk1349.target_located
#print axioms Chunk1349.route_verified
#print axioms Chunk1350.target_located
#print axioms Chunk1350.route_verified
#print axioms Chunk1351.target_located
#print axioms Chunk1351.route_verified
#print axioms Chunk1352.target_located
#print axioms Chunk1352.route_verified
#print axioms Chunk1353.target_located
#print axioms Chunk1353.route_verified
#print axioms Chunk1354.target_located
#print axioms Chunk1354.route_verified
#print axioms Chunk1355.target_located
#print axioms Chunk1355.route_verified
#print axioms Chunk1356.target_located
#print axioms Chunk1356.route_verified
#print axioms Chunk1357.target_located
#print axioms Chunk1357.route_verified
#print axioms Chunk1358.target_located
#print axioms Chunk1358.route_verified
#print axioms Chunk1359.target_located
#print axioms Chunk1359.route_verified
#print axioms Chunk1360.target_located
#print axioms Chunk1360.route_verified
#print axioms Chunk1361.target_located
#print axioms Chunk1361.route_verified
#print axioms Chunk1362.target_located
#print axioms Chunk1362.route_verified
#print axioms Chunk1363.target_located
#print axioms Chunk1363.route_verified
#print axioms Chunk1364.target_located
#print axioms Chunk1364.route_verified
#print axioms Chunk1365.target_located
#print axioms Chunk1365.route_verified
#print axioms Chunk1366.target_located
#print axioms Chunk1366.route_verified
#print axioms Chunk1367.target_located
#print axioms Chunk1367.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
