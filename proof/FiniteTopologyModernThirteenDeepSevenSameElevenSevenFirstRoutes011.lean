module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0264

def targetRow : Rows := [1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 352]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[3, 1, 2, 0, 7, 5, 6, 4, 9, 8, 10, 11]⟩, 249⟩, #v[3, 1, 2, 0, 7, 5, 6, 4, 9, 8, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 9, 10, 8, 11]⟩, 249⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 10, 8, 9, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[3, 1, 0, 2, 5, 7, 6, 4, 9, 10, 8, 11]⟩, 249⟩, #v[2, 1, 3, 0, 7, 4, 6, 5, 10, 8, 9, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[3, 1, 2, 0, 7, 5, 6, 4, 9, 10, 8, 11]⟩, 249⟩, #v[3, 1, 2, 0, 7, 5, 6, 4, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[249]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 249) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 249) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 249) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 249) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 57) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 57) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 249 := by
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

end Chunk0264

namespace Chunk0265

def targetRow : Rows := [1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 480]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 250⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 250⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 250⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 250⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 250⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 250⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 10, 8, 9, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 250⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 250⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 9, 10, 8, 11]⟩, 250⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 10, 8, 9, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 250⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 9, 8, 10, 11]⟩, 250⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 9, 8, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 9, 10, 8, 11]⟩, 250⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[250]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 250) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 250) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 250) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 250) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 58) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 58) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 250 := by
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

end Chunk0265

namespace Chunk0266

def targetRow : Rows := [1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 768]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 251⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 251⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 251⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 251⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 251⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 251⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 9, 10, 8, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 251⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 10, 9, 11]⟩, 251⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 10, 9, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 10, 8, 9, 11]⟩, 251⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 9, 10, 8, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 251⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 8, 10, 9, 11]⟩, 251⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 8, 10, 9, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 10, 8, 9, 11]⟩, 251⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[251]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 251) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 251) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 251) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 251) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 59) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 59) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 251 := by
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

end Chunk0266

namespace Chunk0267

def targetRow : Rows := [1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 800]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 252⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 252⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[2, 0, 1, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 252⟩, #v[1, 2, 0, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 252⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 252⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[2, 0, 1, 3, 4, 6, 7, 5, 8, 10, 9, 11]⟩, 252⟩, #v[1, 2, 0, 3, 4, 7, 5, 6, 8, 10, 9, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 252⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 10, 8, 9, 11]⟩, 252⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 9, 10, 8, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[2, 0, 1, 3, 4, 6, 7, 5, 10, 8, 9, 11]⟩, 252⟩, #v[1, 2, 0, 3, 4, 7, 5, 6, 9, 10, 8, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 252⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 252⟩, #v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[2, 0, 3, 1, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 252⟩, #v[1, 3, 0, 2, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 252⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 2, 3, 1, 6, 4, 5, 7, 8, 10, 9, 11]⟩, 252⟩, #v[0, 3, 1, 2, 5, 6, 4, 7, 8, 10, 9, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[2, 0, 3, 1, 6, 4, 7, 5, 8, 10, 9, 11]⟩, 252⟩, #v[1, 3, 0, 2, 5, 7, 4, 6, 8, 10, 9, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 252⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[252]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 252) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 252) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 252) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 252) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 60) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 60) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 252 := by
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

end Chunk0267

namespace Chunk0268

def targetRow : Rows := [1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 800]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 2, 3, 1, 6, 4, 5, 7, 10, 8, 9, 11]⟩, 252⟩, #v[0, 3, 1, 2, 5, 6, 4, 7, 9, 10, 8, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[2, 0, 3, 1, 6, 4, 7, 5, 10, 8, 9, 11]⟩, 252⟩, #v[1, 3, 0, 2, 5, 7, 4, 6, 9, 10, 8, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 252⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 3, 2, 1, 6, 5, 4, 7, 8, 9, 10, 11]⟩, 252⟩, #v[0, 3, 2, 1, 6, 5, 4, 7, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[2, 3, 0, 1, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 252⟩, #v[2, 3, 0, 1, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 10, 9, 11]⟩, 252⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 10, 9, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 3, 2, 1, 6, 5, 4, 7, 8, 10, 9, 11]⟩, 252⟩, #v[0, 3, 2, 1, 6, 5, 4, 7, 8, 10, 9, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[2, 3, 0, 1, 6, 7, 4, 5, 8, 10, 9, 11]⟩, 252⟩, #v[2, 3, 0, 1, 6, 7, 4, 5, 8, 10, 9, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 10, 8, 9, 11]⟩, 252⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 9, 10, 8, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 3, 2, 1, 6, 5, 4, 7, 10, 8, 9, 11]⟩, 252⟩, #v[0, 3, 2, 1, 6, 5, 4, 7, 9, 10, 8, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[2, 3, 0, 1, 6, 7, 4, 5, 10, 8, 9, 11]⟩, 252⟩, #v[2, 3, 0, 1, 6, 7, 4, 5, 9, 10, 8, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 252⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[3, 0, 2, 1, 6, 5, 7, 4, 8, 9, 10, 11]⟩, 252⟩, #v[1, 3, 2, 0, 7, 5, 4, 6, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[3, 2, 0, 1, 6, 7, 5, 4, 8, 9, 10, 11]⟩, 252⟩, #v[2, 3, 1, 0, 7, 6, 4, 5, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 8, 10, 9, 11]⟩, 252⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 8, 10, 9, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[3, 0, 2, 1, 6, 5, 7, 4, 8, 10, 9, 11]⟩, 252⟩, #v[1, 3, 2, 0, 7, 5, 4, 6, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[252]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 252) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 252) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 252) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 252) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 60) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 60) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 252 := by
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

end Chunk0268

namespace Chunk0269

def targetRow : Rows := [1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 800]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[3, 2, 0, 1, 6, 7, 5, 4, 8, 10, 9, 11]⟩, 252⟩, #v[2, 3, 1, 0, 7, 6, 4, 5, 8, 10, 9, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 10, 8, 9, 11]⟩, 252⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 9, 10, 8, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[3, 0, 2, 1, 6, 5, 7, 4, 10, 8, 9, 11]⟩, 252⟩, #v[1, 3, 2, 0, 7, 5, 4, 6, 9, 10, 8, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[3, 2, 0, 1, 6, 7, 5, 4, 10, 8, 9, 11]⟩, 252⟩, #v[2, 3, 1, 0, 7, 6, 4, 5, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[252]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 252) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 252) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 252) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 252) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 60) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 60) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 252 := by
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

end Chunk0269

namespace Chunk0270

def targetRow : Rows := [1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 864]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 253⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 253⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[1, 2, 0, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 253⟩, #v[2, 0, 1, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 253⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 253⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[1, 2, 0, 3, 4, 7, 5, 6, 8, 10, 9, 11]⟩, 253⟩, #v[2, 0, 1, 3, 4, 6, 7, 5, 8, 10, 9, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 253⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 10, 8, 9, 11]⟩, 253⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 9, 10, 8, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[1, 2, 0, 3, 4, 7, 5, 6, 10, 8, 9, 11]⟩, 253⟩, #v[2, 0, 1, 3, 4, 6, 7, 5, 9, 10, 8, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 253⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[1, 0, 3, 2, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 253⟩, #v[1, 0, 3, 2, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[1, 2, 3, 0, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 253⟩, #v[3, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 253⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[1, 0, 3, 2, 5, 4, 7, 6, 8, 10, 9, 11]⟩, 253⟩, #v[1, 0, 3, 2, 5, 4, 7, 6, 8, 10, 9, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[1, 2, 3, 0, 7, 4, 5, 6, 8, 10, 9, 11]⟩, 253⟩, #v[3, 0, 1, 2, 5, 6, 7, 4, 8, 10, 9, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 253⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[253]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 253) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 253) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 253) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 253) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 61) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 61) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 253 := by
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

end Chunk0270

namespace Chunk0271

def targetRow : Rows := [1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 864]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[1, 0, 3, 2, 5, 4, 7, 6, 10, 8, 9, 11]⟩, 253⟩, #v[1, 0, 3, 2, 5, 4, 7, 6, 9, 10, 8, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[1, 2, 3, 0, 7, 4, 5, 6, 10, 8, 9, 11]⟩, 253⟩, #v[3, 0, 1, 2, 5, 6, 7, 4, 9, 10, 8, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 253⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[1, 3, 0, 2, 5, 7, 4, 6, 8, 9, 10, 11]⟩, 253⟩, #v[2, 0, 3, 1, 6, 4, 7, 5, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[1, 3, 2, 0, 7, 5, 4, 6, 8, 9, 10, 11]⟩, 253⟩, #v[3, 0, 2, 1, 6, 5, 7, 4, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 10, 9, 11]⟩, 253⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 10, 9, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[1, 3, 0, 2, 5, 7, 4, 6, 8, 10, 9, 11]⟩, 253⟩, #v[2, 0, 3, 1, 6, 4, 7, 5, 8, 10, 9, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[1, 3, 2, 0, 7, 5, 4, 6, 8, 10, 9, 11]⟩, 253⟩, #v[3, 0, 2, 1, 6, 5, 7, 4, 8, 10, 9, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 10, 8, 9, 11]⟩, 253⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 9, 10, 8, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[1, 3, 0, 2, 5, 7, 4, 6, 10, 8, 9, 11]⟩, 253⟩, #v[2, 0, 3, 1, 6, 4, 7, 5, 9, 10, 8, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[1, 3, 2, 0, 7, 5, 4, 6, 10, 8, 9, 11]⟩, 253⟩, #v[3, 0, 2, 1, 6, 5, 7, 4, 9, 10, 8, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 253⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[3, 1, 0, 2, 5, 7, 6, 4, 8, 9, 10, 11]⟩, 253⟩, #v[2, 1, 3, 0, 7, 4, 6, 5, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[3, 1, 2, 0, 7, 5, 6, 4, 8, 9, 10, 11]⟩, 253⟩, #v[3, 1, 2, 0, 7, 5, 6, 4, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 8, 10, 9, 11]⟩, 253⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 8, 10, 9, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[3, 1, 0, 2, 5, 7, 6, 4, 8, 10, 9, 11]⟩, 253⟩, #v[2, 1, 3, 0, 7, 4, 6, 5, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[253]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 253) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 253) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 253) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 253) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 61) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 61) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 253 := by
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

end Chunk0271

namespace Chunk0272

def targetRow : Rows := [1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 864]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[3, 1, 2, 0, 7, 5, 6, 4, 8, 10, 9, 11]⟩, 253⟩, #v[3, 1, 2, 0, 7, 5, 6, 4, 8, 10, 9, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 10, 8, 9, 11]⟩, 253⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 9, 10, 8, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[3, 1, 0, 2, 5, 7, 6, 4, 10, 8, 9, 11]⟩, 253⟩, #v[2, 1, 3, 0, 7, 4, 6, 5, 9, 10, 8, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[3, 1, 2, 0, 7, 5, 6, 4, 10, 8, 9, 11]⟩, 253⟩, #v[3, 1, 2, 0, 7, 5, 6, 4, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[253]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 253) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 253) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 253) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 253) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 61) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 61) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 253 := by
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

end Chunk0272

namespace Chunk0273

def targetRow : Rows := [1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 992]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 254⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 254⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 254⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 254⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 254⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 254⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 9, 10, 8, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 254⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 10, 9, 11]⟩, 254⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 10, 9, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 10, 8, 9, 11]⟩, 254⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 9, 10, 8, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 254⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 8, 10, 9, 11]⟩, 254⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 8, 10, 9, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 10, 8, 9, 11]⟩, 254⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[254]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 254) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 254) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 254) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 254) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 62) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 62) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 254 := by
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

end Chunk0273

namespace Chunk0274

def targetRow : Rows := [1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1792]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 255⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 255⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 255⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 255⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[255]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 255) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 255) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 255) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 255) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 63) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 63) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexLeft modelLeaf07Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 255 := by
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

end Chunk0274

namespace Chunk0275

def targetRow : Rows := [1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1824]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 256⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 256⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[2, 0, 1, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 256⟩, #v[1, 2, 0, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 256⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 256⟩, #v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[2, 0, 3, 1, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 256⟩, #v[1, 3, 0, 2, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 256⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 3, 2, 1, 6, 5, 4, 7, 8, 9, 10, 11]⟩, 256⟩, #v[0, 3, 2, 1, 6, 5, 4, 7, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[2, 3, 0, 1, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 256⟩, #v[2, 3, 0, 1, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 256⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[3, 0, 2, 1, 6, 5, 7, 4, 8, 9, 10, 11]⟩, 256⟩, #v[1, 3, 2, 0, 7, 5, 4, 6, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[3, 2, 0, 1, 6, 7, 5, 4, 8, 9, 10, 11]⟩, 256⟩, #v[2, 3, 1, 0, 7, 6, 4, 5, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[256]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 256) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 256) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 256) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 256) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 64) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 64) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexRight modelLeaf07Length (i := 32) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 256 := by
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

end Chunk0275

namespace Chunk0276

def targetRow : Rows := [1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1888]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 257⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 257⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1904, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[1, 2, 0, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 257⟩, #v[2, 0, 1, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 257⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1936], ⟨#v[1, 0, 3, 2, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 257⟩, #v[1, 0, 3, 2, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[1, 2, 3, 0, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 257⟩, #v[3, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 257⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1936], ⟨#v[1, 3, 0, 2, 5, 7, 4, 6, 8, 9, 10, 11]⟩, 257⟩, #v[2, 0, 3, 1, 6, 4, 7, 5, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[1, 3, 2, 0, 7, 5, 4, 6, 8, 9, 10, 11]⟩, 257⟩, #v[3, 0, 2, 1, 6, 5, 7, 4, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[3, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 257⟩, #v[1, 2, 3, 0, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[3, 1, 0, 2, 5, 7, 6, 4, 8, 9, 10, 11]⟩, 257⟩, #v[2, 1, 3, 0, 7, 4, 6, 5, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[3, 1, 2, 0, 7, 5, 6, 4, 8, 9, 10, 11]⟩, 257⟩, #v[3, 1, 2, 0, 7, 5, 6, 4, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[257]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 257) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 257) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 257) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 257) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 65) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 65) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexRight modelLeaf07Length (i := 33) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 257 := by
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

end Chunk0276

namespace Chunk0277

def targetRow : Rows := [1904, 1968, 4048, 4064, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 1968, 4048, 4064, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 258⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 4064, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 258⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 258⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 2, 0, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 258⟩, #v[2, 0, 1, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[1904, 4016, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 258⟩, #v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1904, 4016, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 2, 3, 0, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 258⟩, #v[3, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[2, 0, 1, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 258⟩, #v[1, 2, 0, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[2, 1, 0, 3, 4, 7, 6, 5, 8, 9, 10, 11]⟩, 258⟩, #v[2, 1, 0, 3, 4, 7, 6, 5, 8, 9, 10, 11]), (⟨[3952, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[2, 0, 3, 1, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 258⟩, #v[1, 3, 0, 2, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[3952, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[2, 1, 3, 0, 7, 4, 6, 5, 8, 9, 10, 11]⟩, 258⟩, #v[3, 1, 0, 2, 5, 7, 6, 4, 8, 9, 10, 11]), (⟨[3952, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[2, 3, 0, 1, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 258⟩, #v[2, 3, 0, 1, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3952, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[2, 3, 1, 0, 7, 6, 4, 5, 8, 9, 10, 11]⟩, 258⟩, #v[3, 2, 0, 1, 6, 7, 5, 4, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[258]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 258) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 258) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 258) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 258) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 66) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 66) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexRight modelLeaf07Length (i := 34) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 258 := by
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

end Chunk0277

namespace Chunk0278

def targetRow : Rows := [1904, 1968, 4048, 4064, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 1968, 4048, 4064, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 259⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1904, 1968, 4048, 4064, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 259⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1904, 1968, 4048, 4064, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 259⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[1904, 4016, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 259⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[1904, 4016, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 259⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[1904, 4016, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 9, 10, 8, 11]⟩, 259⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 10, 8, 9, 11]), (⟨[1904, 4016, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 259⟩, #v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[1904, 4016, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 2, 3, 1, 6, 4, 5, 7, 9, 8, 10, 11]⟩, 259⟩, #v[0, 3, 1, 2, 5, 6, 4, 7, 9, 8, 10, 11]), (⟨[1904, 4016, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 2, 3, 1, 6, 4, 5, 7, 9, 10, 8, 11]⟩, 259⟩, #v[0, 3, 1, 2, 5, 6, 4, 7, 10, 8, 9, 11]), (⟨[3952, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[2, 0, 1, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 259⟩, #v[1, 2, 0, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3952, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[2, 0, 1, 3, 4, 6, 7, 5, 9, 8, 10, 11]⟩, 259⟩, #v[1, 2, 0, 3, 4, 7, 5, 6, 9, 8, 10, 11]), (⟨[3952, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[2, 0, 1, 3, 4, 6, 7, 5, 9, 10, 8, 11]⟩, 259⟩, #v[1, 2, 0, 3, 4, 7, 5, 6, 10, 8, 9, 11]), (⟨[3952, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[2, 0, 3, 1, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 259⟩, #v[1, 3, 0, 2, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[3952, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[2, 0, 3, 1, 6, 4, 7, 5, 9, 8, 10, 11]⟩, 259⟩, #v[1, 3, 0, 2, 5, 7, 4, 6, 9, 8, 10, 11]), (⟨[3952, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[2, 0, 3, 1, 6, 4, 7, 5, 9, 10, 8, 11]⟩, 259⟩, #v[1, 3, 0, 2, 5, 7, 4, 6, 10, 8, 9, 11]), (⟨[3952, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[2, 3, 0, 1, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 259⟩, #v[2, 3, 0, 1, 6, 7, 4, 5, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[259]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 259) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 259) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 259) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 259) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 67) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 67) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexRight modelLeaf07Length (i := 35) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 259 := by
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

end Chunk0278

namespace Chunk0279

def targetRow : Rows := [1904, 1968, 4048, 4064, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3952, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[2, 3, 0, 1, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 259⟩, #v[2, 3, 0, 1, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[3952, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[2, 3, 0, 1, 6, 7, 4, 5, 9, 10, 8, 11]⟩, 259⟩, #v[2, 3, 0, 1, 6, 7, 4, 5, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[259]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 259) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 259) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 259) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 259) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 67) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 67) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexRight modelLeaf07Length (i := 35) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 259 := by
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

end Chunk0279

namespace Chunk0280

def targetRow : Rows := [1904, 4016, 4048, 4064, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 4016, 4048, 4064, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 260⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1904, 4016, 4048, 4064, 0, 0, 0, 2048, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 7]⟩, 260⟩, #v[0, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 7]), (⟨[3952, 1968, 4048, 4064, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 260⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3952, 1968, 4048, 4064, 0, 0, 2048, 0, 0, 0, 0, 0], ⟨#v[1, 0, 2, 3, 4, 5, 11, 6, 8, 9, 10, 7]⟩, 260⟩, #v[1, 0, 2, 3, 4, 5, 7, 11, 8, 9, 10, 6]), (⟨[3952, 4016, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 2, 0, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 260⟩, #v[2, 0, 1, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3952, 4016, 2000, 4064, 0, 2048, 0, 0, 0, 0, 0, 0], ⟨#v[1, 2, 0, 3, 4, 11, 5, 6, 8, 9, 10, 7]⟩, 260⟩, #v[2, 0, 1, 3, 4, 6, 7, 11, 8, 9, 10, 5]), (⟨[3952, 4016, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 2, 3, 0, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 260⟩, #v[3, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3952, 4016, 4048, 2016, 2048, 0, 0, 0, 0, 0, 0, 0], ⟨#v[1, 2, 3, 0, 11, 4, 5, 6, 8, 9, 10, 7]⟩, 260⟩, #v[3, 0, 1, 2, 5, 6, 7, 11, 8, 9, 10, 4])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[260]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 260) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 260) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 260) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 260) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 68) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 68) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexRight modelLeaf07Length (i := 36) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 260 := by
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

end Chunk0280

namespace Chunk0281

def targetRow : Rows := [1904, 4016, 4048, 4064, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[1904, 4016, 4048, 4064, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 261⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[1904, 4016, 4048, 4064, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 261⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[1904, 4016, 4048, 4064, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 261⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[3952, 1968, 4048, 4064, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 261⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3952, 1968, 4048, 4064, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 261⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[3952, 1968, 4048, 4064, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 9, 10, 8, 11]⟩, 261⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 10, 8, 9, 11]), (⟨[3952, 4016, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 2, 0, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 261⟩, #v[2, 0, 1, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3952, 4016, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 2, 0, 3, 4, 7, 5, 6, 9, 8, 10, 11]⟩, 261⟩, #v[2, 0, 1, 3, 4, 6, 7, 5, 9, 8, 10, 11]), (⟨[3952, 4016, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 2, 0, 3, 4, 7, 5, 6, 9, 10, 8, 11]⟩, 261⟩, #v[2, 0, 1, 3, 4, 6, 7, 5, 10, 8, 9, 11]), (⟨[3952, 4016, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 2, 3, 0, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 261⟩, #v[3, 0, 1, 2, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3952, 4016, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 2, 3, 0, 7, 4, 5, 6, 9, 8, 10, 11]⟩, 261⟩, #v[3, 0, 1, 2, 5, 6, 7, 4, 9, 8, 10, 11]), (⟨[3952, 4016, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 2, 3, 0, 7, 4, 5, 6, 9, 10, 8, 11]⟩, 261⟩, #v[3, 0, 1, 2, 5, 6, 7, 4, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[261]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 261) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 261) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 261) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 261) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 69) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 69) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexRight modelLeaf07Length (i := 37) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 261 := by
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

end Chunk0281

namespace Chunk0282

def targetRow : Rows := [2032, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 262⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 262⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 262⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[262]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 262) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 262) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 262) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 262) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 70) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 70) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexRight modelLeaf07Length (i := 38) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 262 := by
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

end Chunk0282

namespace Chunk0283

def targetRow : Rows := [2032, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 263⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 263⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 263⟩, #v[0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 10, 8, 7, 11]⟩, 263⟩, #v[0, 2, 1, 3, 4, 5, 6, 10, 9, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[263]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 263) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 263) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 263) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 263) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 71) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 71) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexRight modelLeaf07Length (i := 39) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 263 := by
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

end Chunk0283

namespace Chunk0284

def targetRow : Rows := [2032, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 498]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 498], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 264⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 1652], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 264⟩, #v[0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 496, 3696, 1920, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[0, 2, 11, 3, 4, 5, 6, 9, 10, 7, 8, 1]⟩, 264⟩, #v[0, 11, 1, 3, 4, 5, 6, 9, 10, 7, 8, 2]), (⟨[2032, 2544, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]⟩, 264⟩, #v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[264]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 264) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 264) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 264) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 264) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 72) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 72) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexRight modelLeaf07Length (i := 40) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 264 := by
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

end Chunk0284

namespace Chunk0285

def targetRow : Rows := [2032, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 1928]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 1928], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 265⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 496, 1648, 3968, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 10, 3]⟩, 265⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 10, 3])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[265]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 265) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 265) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 265) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 265) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 73) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 73) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexRight modelLeaf07Length (i := 41) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 265 := by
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

end Chunk0285

namespace Chunk0286

def targetRow : Rows := [2032, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 2033]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 2033], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 266⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 2032], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 266⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[266]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 266) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 266) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 266) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 266) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 74) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 74) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexRight modelLeaf07Length (i := 42) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 266 := by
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

end Chunk0286

namespace Chunk0287

def targetRow : Rows := [2032, 496, 1648, 3968, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 496, 1648, 3968, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 267⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[267]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 267) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 267) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexLeft modelSplit00_13Length (i := 267) (by decide)]
  unfold modelSplit00_13
  rw [modelIndexRight modelSplit00_06Length (i := 267) (by decide)]
  unfold modelSplit06_13
  rw [modelIndexLeft modelSplit06_09Length (i := 75) (by decide)]
  unfold modelSplit06_09
  rw [modelIndexRight modelLeaf06Length (i := 75) (by decide)]
  unfold modelSplit07_09
  rw [modelIndexRight modelLeaf07Length (i := 43) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 267 := by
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

end Chunk0287

#print axioms Chunk0264.target_located
#print axioms Chunk0264.route_verified
#print axioms Chunk0265.target_located
#print axioms Chunk0265.route_verified
#print axioms Chunk0266.target_located
#print axioms Chunk0266.route_verified
#print axioms Chunk0267.target_located
#print axioms Chunk0267.route_verified
#print axioms Chunk0268.target_located
#print axioms Chunk0268.route_verified
#print axioms Chunk0269.target_located
#print axioms Chunk0269.route_verified
#print axioms Chunk0270.target_located
#print axioms Chunk0270.route_verified
#print axioms Chunk0271.target_located
#print axioms Chunk0271.route_verified
#print axioms Chunk0272.target_located
#print axioms Chunk0272.route_verified
#print axioms Chunk0273.target_located
#print axioms Chunk0273.route_verified
#print axioms Chunk0274.target_located
#print axioms Chunk0274.route_verified
#print axioms Chunk0275.target_located
#print axioms Chunk0275.route_verified
#print axioms Chunk0276.target_located
#print axioms Chunk0276.route_verified
#print axioms Chunk0277.target_located
#print axioms Chunk0277.route_verified
#print axioms Chunk0278.target_located
#print axioms Chunk0278.route_verified
#print axioms Chunk0279.target_located
#print axioms Chunk0279.route_verified
#print axioms Chunk0280.target_located
#print axioms Chunk0280.route_verified
#print axioms Chunk0281.target_located
#print axioms Chunk0281.route_verified
#print axioms Chunk0282.target_located
#print axioms Chunk0282.route_verified
#print axioms Chunk0283.target_located
#print axioms Chunk0283.route_verified
#print axioms Chunk0284.target_located
#print axioms Chunk0284.route_verified
#print axioms Chunk0285.target_located
#print axioms Chunk0285.route_verified
#print axioms Chunk0286.target_located
#print axioms Chunk0286.route_verified
#print axioms Chunk0287.target_located
#print axioms Chunk0287.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
