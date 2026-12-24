module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk1392

def targetRow : Rows := [2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[2, 0, 1, 3, 4, 8, 5, 9, 6, 7, 10, 11]⟩, 1255⟩, #v[1, 2, 0, 3, 4, 6, 8, 9, 5, 7, 10, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[2, 0, 1, 3, 4, 8, 9, 5, 6, 7, 10, 11]⟩, 1255⟩, #v[1, 2, 0, 3, 4, 7, 8, 9, 5, 6, 10, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1255⟩, #v[1, 2, 0, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[2, 0, 1, 3, 4, 5, 8, 6, 9, 10, 7, 11]⟩, 1255⟩, #v[1, 2, 0, 3, 4, 5, 7, 10, 6, 8, 9, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[2, 0, 1, 3, 4, 8, 5, 6, 9, 10, 7, 11]⟩, 1255⟩, #v[1, 2, 0, 3, 4, 6, 7, 10, 5, 8, 9, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[2, 0, 1, 3, 4, 5, 8, 9, 6, 10, 7, 11]⟩, 1255⟩, #v[1, 2, 0, 3, 4, 5, 8, 10, 6, 7, 9, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[2, 0, 1, 3, 4, 8, 5, 9, 6, 10, 7, 11]⟩, 1255⟩, #v[1, 2, 0, 3, 4, 6, 8, 10, 5, 7, 9, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[2, 0, 1, 3, 4, 8, 9, 5, 6, 10, 7, 11]⟩, 1255⟩, #v[1, 2, 0, 3, 4, 7, 8, 10, 5, 6, 9, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[2, 0, 1, 3, 4, 5, 8, 9, 10, 6, 7, 11]⟩, 1255⟩, #v[1, 2, 0, 3, 4, 5, 9, 10, 6, 7, 8, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[2, 0, 1, 3, 4, 8, 5, 9, 10, 6, 7, 11]⟩, 1255⟩, #v[1, 2, 0, 3, 4, 6, 9, 10, 5, 7, 8, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[2, 0, 1, 3, 4, 8, 9, 5, 10, 6, 7, 11]⟩, 1255⟩, #v[1, 2, 0, 3, 4, 7, 9, 10, 5, 6, 8, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[2, 0, 1, 3, 4, 8, 9, 10, 5, 6, 7, 11]⟩, 1255⟩, #v[1, 2, 0, 3, 4, 8, 9, 10, 5, 6, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1255]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1255) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1255) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 423) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexLeft modelSplit39_45Length (i := 7) (by decide)]
  unfold modelSplit39_45
  rw [modelIndexLeft modelSplit39_42Length (i := 7) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1255 := by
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

end Chunk1392

namespace Chunk1393

def targetRow : Rows := [2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 480]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1256⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1256⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1256⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 1256⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]⟩, 1256⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1256⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1256⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 10, 8, 11]⟩, 1256⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 10, 6, 9, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 2, 3, 4, 9, 5, 6, 7, 10, 8, 11]⟩, 1256⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 10, 5, 9, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1256⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 10, 7, 8, 11]⟩, 1256⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 10, 6, 8, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 1, 2, 3, 4, 9, 5, 6, 10, 7, 8, 11]⟩, 1256⟩, #v[0, 1, 2, 3, 4, 6, 7, 9, 10, 5, 8, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 1, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11]⟩, 1256⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 1, 2, 3, 4, 9, 5, 10, 6, 7, 8, 11]⟩, 1256⟩, #v[0, 1, 2, 3, 4, 6, 8, 9, 10, 5, 7, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 3, 4, 9, 10, 5, 6, 7, 8, 11]⟩, 1256⟩, #v[0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1256⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1256]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1256) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1256) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 424) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexLeft modelSplit39_45Length (i := 8) (by decide)]
  unfold modelSplit39_45
  rw [modelIndexLeft modelSplit39_42Length (i := 8) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1256 := by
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

end Chunk1393

namespace Chunk1394

def targetRow : Rows := [2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 480]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1256⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1256⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 2, 1, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 1256⟩, #v[0, 2, 1, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 2, 1, 3, 4, 9, 5, 6, 7, 8, 10, 11]⟩, 1256⟩, #v[0, 2, 1, 3, 4, 6, 7, 8, 9, 5, 10, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1256⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1256⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 2, 1, 3, 4, 5, 9, 6, 7, 10, 8, 11]⟩, 1256⟩, #v[0, 2, 1, 3, 4, 5, 7, 8, 10, 6, 9, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 2, 1, 3, 4, 9, 5, 6, 7, 10, 8, 11]⟩, 1256⟩, #v[0, 2, 1, 3, 4, 6, 7, 8, 10, 5, 9, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1256⟩, #v[0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 2, 1, 3, 4, 5, 9, 6, 10, 7, 8, 11]⟩, 1256⟩, #v[0, 2, 1, 3, 4, 5, 7, 9, 10, 6, 8, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 2, 1, 3, 4, 9, 5, 6, 10, 7, 8, 11]⟩, 1256⟩, #v[0, 2, 1, 3, 4, 6, 7, 9, 10, 5, 8, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 2, 1, 3, 4, 5, 9, 10, 6, 7, 8, 11]⟩, 1256⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 10, 6, 7, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 2, 1, 3, 4, 9, 5, 10, 6, 7, 8, 11]⟩, 1256⟩, #v[0, 2, 1, 3, 4, 6, 8, 9, 10, 5, 7, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 2, 1, 3, 4, 9, 10, 5, 6, 7, 8, 11]⟩, 1256⟩, #v[0, 2, 1, 3, 4, 7, 8, 9, 10, 5, 6, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1256⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1256⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1256]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1256) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1256) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 424) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexLeft modelSplit39_45Length (i := 8) (by decide)]
  unfold modelSplit39_45
  rw [modelIndexLeft modelSplit39_42Length (i := 8) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1256 := by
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

end Chunk1394

namespace Chunk1395

def targetRow : Rows := [2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 480]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1256⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[2, 0, 1, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 1256⟩, #v[1, 2, 0, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[2, 0, 1, 3, 4, 9, 5, 6, 7, 8, 10, 11]⟩, 1256⟩, #v[1, 2, 0, 3, 4, 6, 7, 8, 9, 5, 10, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1256⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1256⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[2, 0, 1, 3, 4, 5, 9, 6, 7, 10, 8, 11]⟩, 1256⟩, #v[1, 2, 0, 3, 4, 5, 7, 8, 10, 6, 9, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[2, 0, 1, 3, 4, 9, 5, 6, 7, 10, 8, 11]⟩, 1256⟩, #v[1, 2, 0, 3, 4, 6, 7, 8, 10, 5, 9, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1256⟩, #v[1, 2, 0, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[2, 0, 1, 3, 4, 5, 9, 6, 10, 7, 8, 11]⟩, 1256⟩, #v[1, 2, 0, 3, 4, 5, 7, 9, 10, 6, 8, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[2, 0, 1, 3, 4, 9, 5, 6, 10, 7, 8, 11]⟩, 1256⟩, #v[1, 2, 0, 3, 4, 6, 7, 9, 10, 5, 8, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[2, 0, 1, 3, 4, 5, 9, 10, 6, 7, 8, 11]⟩, 1256⟩, #v[1, 2, 0, 3, 4, 5, 8, 9, 10, 6, 7, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[2, 0, 1, 3, 4, 9, 5, 10, 6, 7, 8, 11]⟩, 1256⟩, #v[1, 2, 0, 3, 4, 6, 8, 9, 10, 5, 7, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[2, 0, 1, 3, 4, 9, 10, 5, 6, 7, 8, 11]⟩, 1256⟩, #v[1, 2, 0, 3, 4, 7, 8, 9, 10, 5, 6, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1256]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1256) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1256) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 424) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexLeft modelSplit39_45Length (i := 8) (by decide)]
  unfold modelSplit39_45
  rw [modelIndexLeft modelSplit39_42Length (i := 8) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1256 := by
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

end Chunk1395

namespace Chunk1396

def targetRow : Rows := [2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 496]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1257⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1257⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1257⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 1257⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]⟩, 1257⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1257⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1257⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 10, 8, 11]⟩, 1257⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 10, 6, 9, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[0, 1, 2, 3, 4, 9, 5, 6, 7, 10, 8, 11]⟩, 1257⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 10, 5, 9, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1257⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 10, 7, 8, 11]⟩, 1257⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 10, 6, 8, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[0, 1, 2, 3, 4, 9, 5, 6, 10, 7, 8, 11]⟩, 1257⟩, #v[0, 1, 2, 3, 4, 6, 7, 9, 10, 5, 8, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[0, 1, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11]⟩, 1257⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[0, 1, 2, 3, 4, 9, 5, 10, 6, 7, 8, 11]⟩, 1257⟩, #v[0, 1, 2, 3, 4, 6, 8, 9, 10, 5, 7, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1936], ⟨#v[0, 1, 2, 3, 4, 9, 10, 5, 6, 7, 8, 11]⟩, 1257⟩, #v[0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1257⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1257]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1257) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1257) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 425) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexLeft modelSplit39_45Length (i := 9) (by decide)]
  unfold modelSplit39_45
  rw [modelIndexLeft modelSplit39_42Length (i := 9) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1257 := by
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

end Chunk1396

namespace Chunk1397

def targetRow : Rows := [2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 496]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1257⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1257⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[0, 2, 1, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 1257⟩, #v[0, 2, 1, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[0, 2, 1, 3, 4, 9, 5, 6, 7, 8, 10, 11]⟩, 1257⟩, #v[0, 2, 1, 3, 4, 6, 7, 8, 9, 5, 10, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1257⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1257⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[0, 2, 1, 3, 4, 5, 9, 6, 7, 10, 8, 11]⟩, 1257⟩, #v[0, 2, 1, 3, 4, 5, 7, 8, 10, 6, 9, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[0, 2, 1, 3, 4, 9, 5, 6, 7, 10, 8, 11]⟩, 1257⟩, #v[0, 2, 1, 3, 4, 6, 7, 8, 10, 5, 9, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1257⟩, #v[0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[0, 2, 1, 3, 4, 5, 9, 6, 10, 7, 8, 11]⟩, 1257⟩, #v[0, 2, 1, 3, 4, 5, 7, 9, 10, 6, 8, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[0, 2, 1, 3, 4, 9, 5, 6, 10, 7, 8, 11]⟩, 1257⟩, #v[0, 2, 1, 3, 4, 6, 7, 9, 10, 5, 8, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[0, 2, 1, 3, 4, 5, 9, 10, 6, 7, 8, 11]⟩, 1257⟩, #v[0, 2, 1, 3, 4, 5, 8, 9, 10, 6, 7, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[0, 2, 1, 3, 4, 9, 5, 10, 6, 7, 8, 11]⟩, 1257⟩, #v[0, 2, 1, 3, 4, 6, 8, 9, 10, 5, 7, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1936], ⟨#v[0, 2, 1, 3, 4, 9, 10, 5, 6, 7, 8, 11]⟩, 1257⟩, #v[0, 2, 1, 3, 4, 7, 8, 9, 10, 5, 6, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1257⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1257⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1257]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1257) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1257) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 425) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexLeft modelSplit39_45Length (i := 9) (by decide)]
  unfold modelSplit39_45
  rw [modelIndexLeft modelSplit39_42Length (i := 9) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1257 := by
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

end Chunk1397

namespace Chunk1398

def targetRow : Rows := [2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 496]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1257⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[2, 0, 1, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 1257⟩, #v[1, 2, 0, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[2, 0, 1, 3, 4, 9, 5, 6, 7, 8, 10, 11]⟩, 1257⟩, #v[1, 2, 0, 3, 4, 6, 7, 8, 9, 5, 10, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1257⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1257⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[2, 0, 1, 3, 4, 5, 9, 6, 7, 10, 8, 11]⟩, 1257⟩, #v[1, 2, 0, 3, 4, 5, 7, 8, 10, 6, 9, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[2, 0, 1, 3, 4, 9, 5, 6, 7, 10, 8, 11]⟩, 1257⟩, #v[1, 2, 0, 3, 4, 6, 7, 8, 10, 5, 9, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[2, 0, 1, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1257⟩, #v[1, 2, 0, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[2, 0, 1, 3, 4, 5, 9, 6, 10, 7, 8, 11]⟩, 1257⟩, #v[1, 2, 0, 3, 4, 5, 7, 9, 10, 6, 8, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[2, 0, 1, 3, 4, 9, 5, 6, 10, 7, 8, 11]⟩, 1257⟩, #v[1, 2, 0, 3, 4, 6, 7, 9, 10, 5, 8, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[2, 0, 1, 3, 4, 5, 9, 10, 6, 7, 8, 11]⟩, 1257⟩, #v[1, 2, 0, 3, 4, 5, 8, 9, 10, 6, 7, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[2, 0, 1, 3, 4, 9, 5, 10, 6, 7, 8, 11]⟩, 1257⟩, #v[1, 2, 0, 3, 4, 6, 8, 9, 10, 5, 7, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1936], ⟨#v[2, 0, 1, 3, 4, 9, 10, 5, 6, 7, 8, 11]⟩, 1257⟩, #v[1, 2, 0, 3, 4, 7, 8, 9, 10, 5, 6, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1257]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1257) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1257) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 425) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexLeft modelSplit39_45Length (i := 9) (by decide)]
  unfold modelSplit39_45
  rw [modelIndexLeft modelSplit39_42Length (i := 9) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1257 := by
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

end Chunk1398

namespace Chunk1399

def targetRow : Rows := [2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 992]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1258⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1258⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1258⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1258⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩, 1258⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[0, 1, 2, 3, 4, 10, 5, 6, 7, 8, 9, 11]⟩, 1258⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1258⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1258⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1258⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[0, 2, 1, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1258⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[0, 2, 1, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩, 1258⟩, #v[0, 2, 1, 3, 4, 5, 7, 8, 9, 10, 6, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[0, 2, 1, 3, 4, 10, 5, 6, 7, 8, 9, 11]⟩, 1258⟩, #v[0, 2, 1, 3, 4, 6, 7, 8, 9, 10, 5, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1258⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1258⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1258⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[2, 0, 1, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1258⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 9, 10, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1258]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1258) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1258) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 426) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexLeft modelSplit39_45Length (i := 10) (by decide)]
  unfold modelSplit39_45
  rw [modelIndexLeft modelSplit39_42Length (i := 10) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1258 := by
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

end Chunk1399

namespace Chunk1400

def targetRow : Rows := [2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 992]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[2, 0, 1, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩, 1258⟩, #v[1, 2, 0, 3, 4, 5, 7, 8, 9, 10, 6, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[2, 0, 1, 3, 4, 10, 5, 6, 7, 8, 9, 11]⟩, 1258⟩, #v[1, 2, 0, 3, 4, 6, 7, 8, 9, 10, 5, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1258]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1258) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1258) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 426) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexLeft modelSplit39_45Length (i := 10) (by decide)]
  unfold modelSplit39_45
  rw [modelIndexLeft modelSplit39_42Length (i := 10) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1258 := by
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

end Chunk1400

namespace Chunk1401

def targetRow : Rows := [2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1008]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1008], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1259⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1259⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1776], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1259⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1904], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1259⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1968], ⟨#v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩, 1259⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]), (⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 2000], ⟨#v[0, 1, 2, 3, 4, 10, 5, 6, 7, 8, 9, 11]⟩, 1259⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1008], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1259⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1520], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1259⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1776], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1259⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1904], ⟨#v[0, 2, 1, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1259⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1968], ⟨#v[0, 2, 1, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩, 1259⟩, #v[0, 2, 1, 3, 4, 5, 7, 8, 9, 10, 6, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 2000], ⟨#v[0, 2, 1, 3, 4, 10, 5, 6, 7, 8, 9, 11]⟩, 1259⟩, #v[0, 2, 1, 3, 4, 6, 7, 8, 9, 10, 5, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1008], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1259⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1520], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1259⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1776], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1259⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1904], ⟨#v[2, 0, 1, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1259⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 9, 10, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1259]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1259) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1259) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 427) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexLeft modelSplit39_45Length (i := 11) (by decide)]
  unfold modelSplit39_45
  rw [modelIndexLeft modelSplit39_42Length (i := 11) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1259 := by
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

end Chunk1401

namespace Chunk1402

def targetRow : Rows := [2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 1008]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 1968], ⟨#v[2, 0, 1, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩, 1259⟩, #v[1, 2, 0, 3, 4, 5, 7, 8, 9, 10, 6, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 2000], ⟨#v[2, 0, 1, 3, 4, 10, 5, 6, 7, 8, 9, 11]⟩, 1259⟩, #v[1, 2, 0, 3, 4, 6, 7, 8, 9, 10, 5, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1259]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1259) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1259) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 427) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexLeft modelSplit39_45Length (i := 11) (by decide)]
  unfold modelSplit39_45
  rw [modelIndexLeft modelSplit39_42Length (i := 11) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1259 := by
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

end Chunk1402

namespace Chunk1403

def targetRow : Rows := [2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 2016]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 2016, 0, 0, 0, 0, 0, 0, 0, 2016], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1260⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 2016], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1260⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 2016], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1260⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1260]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1260) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1260) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 428) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexLeft modelSplit39_45Length (i := 12) (by decide)]
  unfold modelSplit39_45
  rw [modelIndexLeft modelSplit39_42Length (i := 12) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1260 := by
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

end Chunk1403

namespace Chunk1404

def targetRow : Rows := [2032, 2032, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1261⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1261⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 2032, 3584, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1261⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 3584, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1261⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 2032, 3584, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1261⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 3584, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1261⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1261]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1261) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1261) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 429) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexLeft modelSplit39_45Length (i := 13) (by decide)]
  unfold modelSplit39_45
  rw [modelIndexLeft modelSplit39_42Length (i := 13) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1261 := by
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

end Chunk1404

namespace Chunk1405

def targetRow : Rows := [2032, 2032, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1262⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1262⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1262⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 2032, 3840, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1262⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 3840, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1262⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 2032, 3840, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1262⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 2032, 3840, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1262⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 3840, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1262⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 2032, 3840, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1262⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1262]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1262) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1262) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 430) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexLeft modelSplit39_45Length (i := 14) (by decide)]
  unfold modelSplit39_45
  rw [modelIndexLeft modelSplit39_42Length (i := 14) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1262 := by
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

end Chunk1405

namespace Chunk1406

def targetRow : Rows := [2032, 2032, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1263⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1263⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 2032, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1263⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 2032, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1263⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[2032, 4080, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1263⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1263⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1263⟩, #v[0, 2, 1, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1263⟩, #v[0, 2, 1, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1263⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1263⟩, #v[1, 2, 0, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1263⟩, #v[1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 2032, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[2, 0, 1, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1263⟩, #v[1, 2, 0, 3, 4, 5, 6, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1263]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1263) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1263) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 431) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexLeft modelSplit39_45Length (i := 15) (by decide)]
  unfold modelSplit39_45
  rw [modelIndexLeft modelSplit39_42Length (i := 15) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1263 := by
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

end Chunk1406

namespace Chunk1407

def targetRow : Rows := [2032, 2032, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1264⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1264⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1264⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 1264⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[2032, 2032, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 1264⟩, #v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]), (⟨[2032, 4080, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1264⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1264⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 2, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1264⟩, #v[0, 2, 1, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 2, 1, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 1264⟩, #v[0, 2, 1, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[2032, 4080, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 2, 1, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 1264⟩, #v[0, 2, 1, 3, 4, 5, 10, 6, 7, 8, 9, 11]), (⟨[4080, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1264⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[2, 0, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1264⟩, #v[1, 2, 0, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 1264⟩, #v[1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 1264⟩, #v[1, 2, 0, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[4080, 2032, 2032, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[2, 0, 1, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 1264⟩, #v[1, 2, 0, 3, 4, 5, 10, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1264]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1264) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1264) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 432) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexLeft modelSplit39_45Length (i := 16) (by decide)]
  unfold modelSplit39_45
  rw [modelIndexLeft modelSplit39_42Length (i := 16) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1264 := by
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

end Chunk1407

namespace Chunk1408

def targetRow : Rows := [2032, 2032, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1265⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1265⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1265⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 1265⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 1265⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[2032, 2032, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5, 11]⟩, 1265⟩, #v[0, 1, 2, 3, 4, 10, 5, 6, 7, 8, 9, 11]), (⟨[2032, 4080, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1265⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1265⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 2, 1, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1265⟩, #v[0, 2, 1, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 2, 1, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 1265⟩, #v[0, 2, 1, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 2, 1, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 1265⟩, #v[0, 2, 1, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[2032, 4080, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 2, 1, 3, 4, 6, 7, 8, 9, 10, 5, 11]⟩, 1265⟩, #v[0, 2, 1, 3, 4, 10, 5, 6, 7, 8, 9, 11]), (⟨[4080, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1265⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[2, 0, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1265⟩, #v[1, 2, 0, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[2, 0, 1, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 1265⟩, #v[1, 2, 0, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[2, 0, 1, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 1265⟩, #v[1, 2, 0, 3, 4, 8, 5, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1265]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1265) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1265) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 433) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexLeft modelSplit39_45Length (i := 17) (by decide)]
  unfold modelSplit39_45
  rw [modelIndexLeft modelSplit39_42Length (i := 17) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1265 := by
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

end Chunk1408

namespace Chunk1409

def targetRow : Rows := [2032, 2032, 4080, 4064, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[2, 0, 1, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 1265⟩, #v[1, 2, 0, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[4080, 2032, 2032, 4064, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[2, 0, 1, 3, 4, 6, 7, 8, 9, 10, 5, 11]⟩, 1265⟩, #v[1, 2, 0, 3, 4, 10, 5, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1265]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1265) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1265) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 433) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexLeft modelSplit39_45Length (i := 17) (by decide)]
  unfold modelSplit39_45
  rw [modelIndexLeft modelSplit39_42Length (i := 17) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1265 := by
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

end Chunk1409

namespace Chunk1410

def targetRow : Rows := [2032, 2032, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1266⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1266⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1266⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1266⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 1266⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 1266⟩, #v[0, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[2032, 2032, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 4, 11]⟩, 1266⟩, #v[0, 1, 2, 3, 10, 4, 5, 6, 7, 8, 9, 11]), (⟨[2032, 4080, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1266⟩, #v[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1266⟩, #v[0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 2, 1, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1266⟩, #v[0, 2, 1, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 2, 1, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1266⟩, #v[0, 2, 1, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 2, 1, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 1266⟩, #v[0, 2, 1, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 2, 1, 3, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 1266⟩, #v[0, 2, 1, 3, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[2032, 4080, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 2, 1, 3, 5, 6, 7, 8, 9, 10, 4, 11]⟩, 1266⟩, #v[0, 2, 1, 3, 10, 4, 5, 6, 7, 8, 9, 11]), (⟨[2032, 4080, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1266⟩, #v[0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 2, 3, 1, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1266⟩, #v[0, 3, 1, 2, 5, 4, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1266]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1266) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1266) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 434) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexLeft modelSplit39_45Length (i := 18) (by decide)]
  unfold modelSplit39_45
  rw [modelIndexLeft modelSplit39_42Length (i := 18) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1266 := by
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

end Chunk1410

namespace Chunk1411

def targetRow : Rows := [2032, 2032, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 2, 3, 1, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1266⟩, #v[0, 3, 1, 2, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 2, 3, 1, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1266⟩, #v[0, 3, 1, 2, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 2, 3, 1, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 1266⟩, #v[0, 3, 1, 2, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 2, 3, 1, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 1266⟩, #v[0, 3, 1, 2, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[2032, 4080, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 2, 3, 1, 5, 6, 7, 8, 9, 10, 4, 11]⟩, 1266⟩, #v[0, 3, 1, 2, 10, 4, 5, 6, 7, 8, 9, 11]), (⟨[4080, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1266⟩, #v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[2, 0, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1266⟩, #v[1, 2, 0, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[2, 0, 1, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1266⟩, #v[1, 2, 0, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[2, 0, 1, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1266⟩, #v[1, 2, 0, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[2, 0, 1, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 1266⟩, #v[1, 2, 0, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[2, 0, 1, 3, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 1266⟩, #v[1, 2, 0, 3, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[4080, 2032, 2032, 4080, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[2, 0, 1, 3, 5, 6, 7, 8, 9, 10, 4, 11]⟩, 1266⟩, #v[1, 2, 0, 3, 10, 4, 5, 6, 7, 8, 9, 11]), (⟨[4080, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1266⟩, #v[1, 3, 0, 2, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[2, 0, 3, 1, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1266⟩, #v[1, 3, 0, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[2, 0, 3, 1, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1266⟩, #v[1, 3, 0, 2, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[2, 0, 3, 1, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1266⟩, #v[1, 3, 0, 2, 7, 4, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1266]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1266) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1266) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 434) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexLeft modelSplit39_45Length (i := 18) (by decide)]
  unfold modelSplit39_45
  rw [modelIndexLeft modelSplit39_42Length (i := 18) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1266 := by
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

end Chunk1411

namespace Chunk1412

def targetRow : Rows := [2032, 2032, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[2, 0, 3, 1, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 1266⟩, #v[1, 3, 0, 2, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[2, 0, 3, 1, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 1266⟩, #v[1, 3, 0, 2, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[4080, 2032, 4080, 2032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[2, 0, 3, 1, 5, 6, 7, 8, 9, 10, 4, 11]⟩, 1266⟩, #v[1, 3, 0, 2, 10, 4, 5, 6, 7, 8, 9, 11]), (⟨[4080, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1266⟩, #v[2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[2, 3, 0, 1, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1266⟩, #v[2, 3, 0, 1, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[2, 3, 0, 1, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1266⟩, #v[2, 3, 0, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[2, 3, 0, 1, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 1266⟩, #v[2, 3, 0, 1, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[2, 3, 0, 1, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 1266⟩, #v[2, 3, 0, 1, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[4080, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[2, 3, 0, 1, 5, 6, 7, 8, 9, 4, 10, 11]⟩, 1266⟩, #v[2, 3, 0, 1, 9, 4, 5, 6, 7, 8, 10, 11]), (⟨[4080, 4080, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[2, 3, 0, 1, 5, 6, 7, 8, 9, 10, 4, 11]⟩, 1266⟩, #v[2, 3, 0, 1, 10, 4, 5, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1266]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1266) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1266) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 434) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexLeft modelSplit39_45Length (i := 18) (by decide)]
  unfold modelSplit39_45
  rw [modelIndexLeft modelSplit39_42Length (i := 18) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1266 := by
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

end Chunk1412

namespace Chunk1413

def targetRow : Rows := [2032, 2544, 3696, 1920, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2544, 3696, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1267⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2544, 3696, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1267⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2544, 3696, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1267⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1267]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1267) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1267) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 435) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexLeft modelSplit39_45Length (i := 19) (by decide)]
  unfold modelSplit39_45
  rw [modelIndexLeft modelSplit39_42Length (i := 19) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1267 := by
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

end Chunk1413

namespace Chunk1414

def targetRow : Rows := [2032, 3056, 1136, 1920, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 3056, 1136, 1920, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1268⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1268]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1268) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1268) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 436) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexLeft modelSplit39_45Length (i := 20) (by decide)]
  unfold modelSplit39_45
  rw [modelIndexLeft modelSplit39_42Length (i := 20) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1268 := by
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

end Chunk1414

namespace Chunk1415

def targetRow : Rows := [2032, 3056, 1136, 1920, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 3056, 1136, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1269⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 3056, 1136, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1269⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 3056, 1136, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1269⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 3056, 1136, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 3, 2, 7, 8, 9, 4, 5, 6, 10, 11]⟩, 1269⟩, #v[0, 1, 3, 2, 7, 8, 9, 4, 5, 6, 10, 11]), (⟨[2032, 3056, 1136, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 3, 2, 7, 8, 9, 5, 4, 6, 10, 11]⟩, 1269⟩, #v[0, 1, 3, 2, 8, 7, 9, 4, 5, 6, 10, 11]), (⟨[2032, 3056, 1136, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 3, 2, 7, 8, 9, 5, 6, 4, 10, 11]⟩, 1269⟩, #v[0, 1, 3, 2, 9, 7, 8, 4, 5, 6, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1269]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 1269) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexRight modelSplit00_26Length (i := 1269) (by decide)]
  unfold modelSplit26_52
  rw [modelIndexRight modelSplit26_39Length (i := 437) (by decide)]
  unfold modelSplit39_52
  rw [modelIndexLeft modelSplit39_45Length (i := 21) (by decide)]
  unfold modelSplit39_45
  rw [modelIndexLeft modelSplit39_42Length (i := 21) (by decide)]
  unfold modelSplit39_42
  rw [modelIndexLeft modelLeaf39Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1269 := by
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

end Chunk1415

#print axioms Chunk1392.target_located
#print axioms Chunk1392.route_verified
#print axioms Chunk1393.target_located
#print axioms Chunk1393.route_verified
#print axioms Chunk1394.target_located
#print axioms Chunk1394.route_verified
#print axioms Chunk1395.target_located
#print axioms Chunk1395.route_verified
#print axioms Chunk1396.target_located
#print axioms Chunk1396.route_verified
#print axioms Chunk1397.target_located
#print axioms Chunk1397.route_verified
#print axioms Chunk1398.target_located
#print axioms Chunk1398.route_verified
#print axioms Chunk1399.target_located
#print axioms Chunk1399.route_verified
#print axioms Chunk1400.target_located
#print axioms Chunk1400.route_verified
#print axioms Chunk1401.target_located
#print axioms Chunk1401.route_verified
#print axioms Chunk1402.target_located
#print axioms Chunk1402.route_verified
#print axioms Chunk1403.target_located
#print axioms Chunk1403.route_verified
#print axioms Chunk1404.target_located
#print axioms Chunk1404.route_verified
#print axioms Chunk1405.target_located
#print axioms Chunk1405.route_verified
#print axioms Chunk1406.target_located
#print axioms Chunk1406.route_verified
#print axioms Chunk1407.target_located
#print axioms Chunk1407.route_verified
#print axioms Chunk1408.target_located
#print axioms Chunk1408.route_verified
#print axioms Chunk1409.target_located
#print axioms Chunk1409.route_verified
#print axioms Chunk1410.target_located
#print axioms Chunk1410.route_verified
#print axioms Chunk1411.target_located
#print axioms Chunk1411.route_verified
#print axioms Chunk1412.target_located
#print axioms Chunk1412.route_verified
#print axioms Chunk1413.target_located
#print axioms Chunk1413.route_verified
#print axioms Chunk1414.target_located
#print axioms Chunk1414.route_verified
#print axioms Chunk1415.target_located
#print axioms Chunk1415.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
