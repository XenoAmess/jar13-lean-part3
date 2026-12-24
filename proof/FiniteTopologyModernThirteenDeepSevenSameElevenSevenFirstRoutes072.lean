module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk1728

def targetRow : Rows := [2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1072]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 1548⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[1, 0, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 1548⟩, #v[1, 0, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[1, 0, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 1548⟩, #v[1, 0, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 1548⟩, #v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1548]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1548) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1548) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 716) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexRight modelSplit39_45Length (i := 300) (by decide)]
  unfold modelSplit45_52
  rw [modelIndexRight modelSplit45_48Length (i := 108) (by decide)]
  unfold modelSplit48_52
  rw [modelIndexLeft modelSplit48_50Length (i := 12) (by decide)]
  unfold modelSplit48_50
  rw [modelIndexLeft modelLeaf48Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1548 := by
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

end Chunk1728

namespace Chunk1729

def targetRow : Rows := [2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1136]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1549⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1549⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1549⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1549⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1549⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 1549⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 1549⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1549⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 1549⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 1549⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1549⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1549⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1549⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1549⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1549⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 1549⟩, #v[1, 0, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1549]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1549) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1549) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 717) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexRight modelSplit39_45Length (i := 301) (by decide)]
  unfold modelSplit45_52
  rw [modelIndexRight modelSplit45_48Length (i := 109) (by decide)]
  unfold modelSplit48_52
  rw [modelIndexLeft modelSplit48_50Length (i := 13) (by decide)]
  unfold modelSplit48_50
  rw [modelIndexLeft modelLeaf48Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1549 := by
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

end Chunk1729

namespace Chunk1730

def targetRow : Rows := [2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1136]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[1, 0, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 1549⟩, #v[1, 0, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1549⟩, #v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[1, 0, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 1549⟩, #v[1, 0, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 1549⟩, #v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1549]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1549) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1549) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 717) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexRight modelSplit39_45Length (i := 301) (by decide)]
  unfold modelSplit45_52
  rw [modelIndexRight modelSplit45_48Length (i := 109) (by decide)]
  unfold modelSplit48_52
  rw [modelIndexLeft modelSplit48_50Length (i := 13) (by decide)]
  unfold modelSplit48_50
  rw [modelIndexLeft modelLeaf48Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1549 := by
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

end Chunk1730

namespace Chunk1731

def targetRow : Rows := [2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1264]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1550⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1550⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1550⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 1550⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 1550⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1550⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1550⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1550⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 1550⟩, #v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 1550⟩, #v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1550]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1550) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1550) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 718) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexRight modelSplit39_45Length (i := 302) (by decide)]
  unfold modelSplit45_52
  rw [modelIndexRight modelSplit45_48Length (i := 110) (by decide)]
  unfold modelSplit48_52
  rw [modelIndexLeft modelSplit48_50Length (i := 14) (by decide)]
  unfold modelSplit48_50
  rw [modelIndexLeft modelLeaf48Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1550 := by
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

end Chunk1731

namespace Chunk1732

def targetRow : Rows := [2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1520]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1551⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1551⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1551]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1551) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1551) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 719) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexRight modelSplit39_45Length (i := 303) (by decide)]
  unfold modelSplit45_52
  rw [modelIndexRight modelSplit45_48Length (i := 111) (by decide)]
  unfold modelSplit48_52
  rw [modelIndexLeft modelSplit48_50Length (i := 15) (by decide)]
  unfold modelSplit48_50
  rw [modelIndexLeft modelLeaf48Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1551 := by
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

end Chunk1732

namespace Chunk1733

def targetRow : Rows := [2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1536]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1552⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1552⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1552]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1552) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1552) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 720) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexRight modelSplit39_45Length (i := 304) (by decide)]
  unfold modelSplit45_52
  rw [modelIndexRight modelSplit45_48Length (i := 112) (by decide)]
  unfold modelSplit48_52
  rw [modelIndexLeft modelSplit48_50Length (i := 16) (by decide)]
  unfold modelSplit48_50
  rw [modelIndexLeft modelLeaf48Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1552 := by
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

end Chunk1733

namespace Chunk1734

def targetRow : Rows := [2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1552]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1553⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1553⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1553⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1553⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 1553⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1553⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1553⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1553⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1553⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 1553⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1553]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1553) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1553) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 721) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexRight modelSplit39_45Length (i := 305) (by decide)]
  unfold modelSplit45_52
  rw [modelIndexRight modelSplit45_48Length (i := 113) (by decide)]
  unfold modelSplit48_52
  rw [modelIndexLeft modelSplit48_50Length (i := 17) (by decide)]
  unfold modelSplit48_50
  rw [modelIndexLeft modelLeaf48Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1553 := by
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

end Chunk1734

namespace Chunk1735

def targetRow : Rows := [2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1584]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1554⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1554⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1554⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1554⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1554⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1554⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 1554⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 1, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 1554⟩, #v[0, 1, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 1, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 1554⟩, #v[0, 1, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 1554⟩, #v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1554⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1554⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1554⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1554⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 1554⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 1554⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1554]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1554) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1554) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 722) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexRight modelSplit39_45Length (i := 306) (by decide)]
  unfold modelSplit45_52
  rw [modelIndexRight modelSplit45_48Length (i := 114) (by decide)]
  unfold modelSplit48_52
  rw [modelIndexLeft modelSplit48_50Length (i := 18) (by decide)]
  unfold modelSplit48_50
  rw [modelIndexLeft modelLeaf48Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1554 := by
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

end Chunk1735

namespace Chunk1736

def targetRow : Rows := [2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1584]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 1554⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[1, 0, 2, 3, 6, 4, 7, 8, 5, 9, 10, 11]⟩, 1554⟩, #v[1, 0, 2, 3, 5, 8, 4, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[1, 0, 2, 3, 6, 7, 4, 8, 5, 9, 10, 11]⟩, 1554⟩, #v[1, 0, 2, 3, 6, 8, 4, 5, 7, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]⟩, 1554⟩, #v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1554]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1554) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1554) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 722) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexRight modelSplit39_45Length (i := 306) (by decide)]
  unfold modelSplit45_52
  rw [modelIndexRight modelSplit45_48Length (i := 114) (by decide)]
  unfold modelSplit48_52
  rw [modelIndexLeft modelSplit48_50Length (i := 18) (by decide)]
  unfold modelSplit48_50
  rw [modelIndexLeft modelLeaf48Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1554 := by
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

end Chunk1736

namespace Chunk1737

def targetRow : Rows := [2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1648]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1555⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1555⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1555⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1555⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1555⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 1555⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[0, 1, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 1555⟩, #v[0, 1, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1936], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1555⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[0, 1, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 1555⟩, #v[0, 1, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[0, 1, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 1555⟩, #v[0, 1, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1555⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1555⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 1555⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 1555⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1555⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 1555⟩, #v[1, 0, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1555]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1555) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1555) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 723) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexRight modelSplit39_45Length (i := 307) (by decide)]
  unfold modelSplit45_52
  rw [modelIndexRight modelSplit45_48Length (i := 115) (by decide)]
  unfold modelSplit48_52
  rw [modelIndexLeft modelSplit48_50Length (i := 19) (by decide)]
  unfold modelSplit48_50
  rw [modelIndexLeft modelLeaf48Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1555 := by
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

end Chunk1737

namespace Chunk1738

def targetRow : Rows := [2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1648]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[1, 0, 2, 3, 7, 4, 5, 8, 6, 9, 10, 11]⟩, 1555⟩, #v[1, 0, 2, 3, 5, 6, 8, 4, 7, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1936], ⟨#v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1555⟩, #v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[1, 0, 2, 3, 7, 4, 8, 5, 6, 9, 10, 11]⟩, 1555⟩, #v[1, 0, 2, 3, 5, 7, 8, 4, 6, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩, 1555⟩, #v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1555]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1555) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1555) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 723) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexRight modelSplit39_45Length (i := 307) (by decide)]
  unfold modelSplit45_52
  rw [modelIndexRight modelSplit45_48Length (i := 115) (by decide)]
  unfold modelSplit48_52
  rw [modelIndexLeft modelSplit48_50Length (i := 19) (by decide)]
  unfold modelSplit48_50
  rw [modelIndexLeft modelLeaf48Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1555 := by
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

end Chunk1738

namespace Chunk1739

def targetRow : Rows := [2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1776]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1776], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1556⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1904], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1556⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1968], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1556⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 2000], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 1556⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[2032, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 2016], ⟨#v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 1556⟩, #v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1776], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1556⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1904], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1556⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1968], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 1556⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 2000], ⟨#v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 1556⟩, #v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[4080, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 2016], ⟨#v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩, 1556⟩, #v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1556]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1556) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1556) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 724) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexRight modelSplit39_45Length (i := 308) (by decide)]
  unfold modelSplit45_52
  rw [modelIndexRight modelSplit45_48Length (i := 116) (by decide)]
  unfold modelSplit48_52
  rw [modelIndexLeft modelSplit48_50Length (i := 20) (by decide)]
  unfold modelSplit48_50
  rw [modelIndexLeft modelLeaf48Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1556 := by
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

end Chunk1739

namespace Chunk1740

def targetRow : Rows := [2032, 4080, 1520, 3584, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1520, 3584, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1557⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1520, 3584, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1557⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1557]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1557) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1557) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 725) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexRight modelSplit39_45Length (i := 309) (by decide)]
  unfold modelSplit45_52
  rw [modelIndexRight modelSplit45_48Length (i := 117) (by decide)]
  unfold modelSplit48_52
  rw [modelIndexLeft modelSplit48_50Length (i := 21) (by decide)]
  unfold modelSplit48_50
  rw [modelIndexLeft modelLeaf48Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1557 := by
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

end Chunk1740

namespace Chunk1741

def targetRow : Rows := [2032, 4080, 1520, 3584, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1520, 3584, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1558⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1520, 3584, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1558⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1558]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1558) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1558) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 726) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexRight modelSplit39_45Length (i := 310) (by decide)]
  unfold modelSplit45_52
  rw [modelIndexRight modelSplit45_48Length (i := 118) (by decide)]
  unfold modelSplit48_52
  rw [modelIndexLeft modelSplit48_50Length (i := 22) (by decide)]
  unfold modelSplit48_50
  rw [modelIndexLeft modelLeaf48Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1558 := by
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

end Chunk1741

namespace Chunk1742

def targetRow : Rows := [2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1559⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1559⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1559]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1559) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1559) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 727) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexRight modelSplit39_45Length (i := 311) (by decide)]
  unfold modelSplit45_52
  rw [modelIndexRight modelSplit45_48Length (i := 119) (by decide)]
  unfold modelSplit48_52
  rw [modelIndexLeft modelSplit48_50Length (i := 23) (by decide)]
  unfold modelSplit48_50
  rw [modelIndexLeft modelLeaf48Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1559 := by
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

end Chunk1742

namespace Chunk1743

def targetRow : Rows := [2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1560⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1560⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1560]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1560) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1560) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 728) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexRight modelSplit39_45Length (i := 312) (by decide)]
  unfold modelSplit45_52
  rw [modelIndexRight modelSplit45_48Length (i := 120) (by decide)]
  unfold modelSplit48_52
  rw [modelIndexLeft modelSplit48_50Length (i := 24) (by decide)]
  unfold modelSplit48_50
  rw [modelIndexLeft modelLeaf48Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1560 := by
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

end Chunk1743

namespace Chunk1744

def targetRow : Rows := [2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1561⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1561⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1561⟩, #v[0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 3, 2, 4, 7, 8, 6, 5, 9, 10, 11]⟩, 1561⟩, #v[0, 1, 3, 2, 4, 8, 7, 5, 6, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1561⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1561⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1561⟩, #v[1, 0, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 3, 2, 4, 7, 8, 6, 5, 9, 10, 11]⟩, 1561⟩, #v[1, 0, 3, 2, 4, 8, 7, 5, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1561]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1561) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1561) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 729) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexRight modelSplit39_45Length (i := 313) (by decide)]
  unfold modelSplit45_52
  rw [modelIndexRight modelSplit45_48Length (i := 121) (by decide)]
  unfold modelSplit48_52
  rw [modelIndexLeft modelSplit48_50Length (i := 25) (by decide)]
  unfold modelSplit48_50
  rw [modelIndexLeft modelLeaf48Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1561 := by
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

end Chunk1744

namespace Chunk1745

def targetRow : Rows := [2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1562⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1562⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1562⟩, #v[0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[0, 1, 3, 2, 4, 7, 8, 6, 5, 9, 10, 11]⟩, 1562⟩, #v[0, 1, 3, 2, 4, 8, 7, 5, 6, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1562⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1562⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[1, 0, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1562⟩, #v[1, 0, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[1, 0, 3, 2, 4, 7, 8, 6, 5, 9, 10, 11]⟩, 1562⟩, #v[1, 0, 3, 2, 4, 8, 7, 5, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1562]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1562) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1562) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 730) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexRight modelSplit39_45Length (i := 314) (by decide)]
  unfold modelSplit45_52
  rw [modelIndexRight modelSplit45_48Length (i := 122) (by decide)]
  unfold modelSplit48_52
  rw [modelIndexLeft modelSplit48_50Length (i := 26) (by decide)]
  unfold modelSplit48_50
  rw [modelIndexLeft modelLeaf48Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1562 := by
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

end Chunk1745

namespace Chunk1746

def targetRow : Rows := [2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 96]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1563⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1563⟩, #v[0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1563⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[1, 0, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1563⟩, #v[1, 0, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1563]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1563) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1563) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 731) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexRight modelSplit39_45Length (i := 315) (by decide)]
  unfold modelSplit45_52
  rw [modelIndexRight modelSplit45_48Length (i := 123) (by decide)]
  unfold modelSplit48_52
  rw [modelIndexLeft modelSplit48_50Length (i := 27) (by decide)]
  unfold modelSplit48_50
  rw [modelIndexLeft modelLeaf48Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1563 := by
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

end Chunk1746

namespace Chunk1747

def targetRow : Rows := [2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1564⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1564⟩, #v[0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1564⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[1, 0, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1564⟩, #v[1, 0, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1564]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1564) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1564) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 732) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexRight modelSplit39_45Length (i := 316) (by decide)]
  unfold modelSplit45_52
  rw [modelIndexRight modelSplit45_48Length (i := 124) (by decide)]
  unfold modelSplit48_52
  rw [modelIndexLeft modelSplit48_50Length (i := 28) (by decide)]
  unfold modelSplit48_50
  rw [modelIndexLeft modelLeaf48Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1564 := by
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

end Chunk1747

namespace Chunk1748

def targetRow : Rows := [2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 160]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1565⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1565⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1565⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11]⟩, 1565⟩, #v[0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1565⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1565⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1565⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[1, 0, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11]⟩, 1565⟩, #v[1, 0, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1565]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1565) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1565) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 733) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexRight modelSplit39_45Length (i := 317) (by decide)]
  unfold modelSplit45_52
  rw [modelIndexRight modelSplit45_48Length (i := 125) (by decide)]
  unfold modelSplit48_52
  rw [modelIndexLeft modelSplit48_50Length (i := 29) (by decide)]
  unfold modelSplit48_50
  rw [modelIndexLeft modelLeaf48Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1565 := by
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

end Chunk1748

namespace Chunk1749

def targetRow : Rows := [2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 176]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1566⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1566⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1566⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11]⟩, 1566⟩, #v[0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1566⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1566⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1566⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[1, 0, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11]⟩, 1566⟩, #v[1, 0, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1566]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1566) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1566) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 734) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexRight modelSplit39_45Length (i := 318) (by decide)]
  unfold modelSplit45_52
  rw [modelIndexRight modelSplit45_48Length (i := 126) (by decide)]
  unfold modelSplit48_52
  rw [modelIndexLeft modelSplit48_50Length (i := 30) (by decide)]
  unfold modelSplit48_50
  rw [modelIndexLeft modelLeaf48Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1566 := by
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

end Chunk1749

namespace Chunk1750

def targetRow : Rows := [2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 224]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1567⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1567⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1567⟩, #v[0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 1, 3, 2, 4, 8, 7, 5, 6, 9, 10, 11]⟩, 1567⟩, #v[0, 1, 3, 2, 4, 7, 8, 6, 5, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1567⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1567⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[1, 0, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1567⟩, #v[1, 0, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[1, 0, 3, 2, 4, 8, 7, 5, 6, 9, 10, 11]⟩, 1567⟩, #v[1, 0, 3, 2, 4, 7, 8, 6, 5, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1567]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1567) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1567) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 735) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexRight modelSplit39_45Length (i := 319) (by decide)]
  unfold modelSplit45_52
  rw [modelIndexRight modelSplit45_48Length (i := 127) (by decide)]
  unfold modelSplit48_52
  rw [modelIndexLeft modelSplit48_50Length (i := 31) (by decide)]
  unfold modelSplit48_50
  rw [modelIndexLeft modelLeaf48Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1567 := by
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

end Chunk1750

namespace Chunk1751

def targetRow : Rows := [2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1568⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1568⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1568⟩, #v[0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[2032, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[0, 1, 3, 2, 4, 8, 7, 5, 6, 9, 10, 11]⟩, 1568⟩, #v[0, 1, 3, 2, 4, 7, 8, 6, 5, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1568⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1568⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[1, 0, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 1568⟩, #v[1, 0, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[4080, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[1, 0, 3, 2, 4, 8, 7, 5, 6, 9, 10, 11]⟩, 1568⟩, #v[1, 0, 3, 2, 4, 7, 8, 6, 5, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1568]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1568) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1568) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 736) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexRight modelSplit39_45Length (i := 320) (by decide)]
  unfold modelSplit45_52
  rw [modelIndexRight modelSplit45_48Length (i := 128) (by decide)]
  unfold modelSplit48_52
  rw [modelIndexLeft modelSplit48_50Length (i := 32) (by decide)]
  unfold modelSplit48_50
  rw [modelIndexRight modelLeaf48Length (i := 32) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1568 := by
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

end Chunk1751

#print axioms Chunk1728.target_located
#print axioms Chunk1728.route_verified
#print axioms Chunk1729.target_located
#print axioms Chunk1729.route_verified
#print axioms Chunk1730.target_located
#print axioms Chunk1730.route_verified
#print axioms Chunk1731.target_located
#print axioms Chunk1731.route_verified
#print axioms Chunk1732.target_located
#print axioms Chunk1732.route_verified
#print axioms Chunk1733.target_located
#print axioms Chunk1733.route_verified
#print axioms Chunk1734.target_located
#print axioms Chunk1734.route_verified
#print axioms Chunk1735.target_located
#print axioms Chunk1735.route_verified
#print axioms Chunk1736.target_located
#print axioms Chunk1736.route_verified
#print axioms Chunk1737.target_located
#print axioms Chunk1737.route_verified
#print axioms Chunk1738.target_located
#print axioms Chunk1738.route_verified
#print axioms Chunk1739.target_located
#print axioms Chunk1739.route_verified
#print axioms Chunk1740.target_located
#print axioms Chunk1740.route_verified
#print axioms Chunk1741.target_located
#print axioms Chunk1741.route_verified
#print axioms Chunk1742.target_located
#print axioms Chunk1742.route_verified
#print axioms Chunk1743.target_located
#print axioms Chunk1743.route_verified
#print axioms Chunk1744.target_located
#print axioms Chunk1744.route_verified
#print axioms Chunk1745.target_located
#print axioms Chunk1745.route_verified
#print axioms Chunk1746.target_located
#print axioms Chunk1746.route_verified
#print axioms Chunk1747.target_located
#print axioms Chunk1747.route_verified
#print axioms Chunk1748.target_located
#print axioms Chunk1748.route_verified
#print axioms Chunk1749.target_located
#print axioms Chunk1749.route_verified
#print axioms Chunk1750.target_located
#print axioms Chunk1750.route_verified
#print axioms Chunk1751.target_located
#print axioms Chunk1751.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
