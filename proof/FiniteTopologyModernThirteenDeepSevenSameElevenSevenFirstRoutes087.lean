module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk2088

def targetRow : Rows := [2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 384]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1891⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1891⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1891⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1891⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1891⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1891⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1891]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1891) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 227) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 227) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 227) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 35) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 35) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexLeft modelLeaf59Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1891 := by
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

end Chunk2088

namespace Chunk2089

def targetRow : Rows := [2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 400]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1892⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1892⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1892⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1892⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 1892⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 1892⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1892⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 1892⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 9, 10, 8, 11]⟩, 1892⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1892⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1892⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1892⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1892⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 1892⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 1892⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1892⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1892]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1892) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 228) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 228) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 228) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 36) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 36) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexLeft modelLeaf59Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1892 := by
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

end Chunk2089

namespace Chunk2090

def targetRow : Rows := [2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 400]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 1892⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 9, 10, 8, 11]⟩, 1892⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1892]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1892) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 228) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 228) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 228) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 36) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 36) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexLeft modelLeaf59Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1892 := by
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

end Chunk2090

namespace Chunk2091

def targetRow : Rows := [2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 432]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1893⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1893⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1893⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1893⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 1893⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]⟩, 1893⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1893⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8, 11]⟩, 1893⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 9, 10, 8, 11]⟩, 1893⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1893⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1893⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1893⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1893⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 1893⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]⟩, 1893⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1893⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1893]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1893) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 229) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 229) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 229) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 37) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 37) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexLeft modelLeaf59Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1893 := by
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

end Chunk2091

namespace Chunk2092

def targetRow : Rows := [2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 432]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 9, 10, 8, 11]⟩, 1893⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 9, 10, 8, 11]⟩, 1893⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1893]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1893) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 229) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 229) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 229) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 37) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 37) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexLeft modelLeaf59Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1893 := by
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

end Chunk2092

namespace Chunk2093

def targetRow : Rows := [2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 496]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1894⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1894⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1894⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1894⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1894⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1894⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1894]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1894) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 230) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 230) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 230) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 38) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 38) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexLeft modelLeaf59Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1894 := by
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

end Chunk2093

namespace Chunk2094

def targetRow : Rows := [2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 768]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1895⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1895⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1895⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1895⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1895⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1895⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1895]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1895) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 231) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 231) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 231) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 39) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 39) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexLeft modelLeaf59Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1895 := by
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

end Chunk2094

namespace Chunk2095

def targetRow : Rows := [2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 784]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1896⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1896⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1896⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1896⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 1896⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 10, 9, 11]⟩, 1896⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1896⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 1896⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 10, 8, 9, 11]⟩, 1896⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1896⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1896⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1896⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1896⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 1896⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 10, 9, 11]⟩, 1896⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1896⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1896]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1896) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 232) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 232) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 232) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 40) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 40) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexLeft modelLeaf59Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1896 := by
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

end Chunk2095

namespace Chunk2096

def targetRow : Rows := [2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 784]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 1896⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 10, 8, 9, 11]⟩, 1896⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1896]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1896) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 232) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 232) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 232) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 40) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 40) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexLeft modelLeaf59Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1896 := by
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

end Chunk2096

namespace Chunk2097

def targetRow : Rows := [2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 816]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1897⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1897⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1897⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1897⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 1897⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]⟩, 1897⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1897⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 10, 8, 9, 11]⟩, 1897⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 10, 8, 9, 11]⟩, 1897⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1897⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1897⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1897⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1897⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 1897⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]⟩, 1897⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1897⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1897]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1897) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 233) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 233) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 233) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 41) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 41) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexLeft modelLeaf59Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1897 := by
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

end Chunk2097

namespace Chunk2098

def targetRow : Rows := [2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 816]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 10, 8, 9, 11]⟩, 1897⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 10, 8, 9, 11]⟩, 1897⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1897]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1897) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 233) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 233) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 233) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 41) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 41) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexLeft modelLeaf59Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1897 := by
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

end Chunk2098

namespace Chunk2099

def targetRow : Rows := [2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 880]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1898⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1898⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1898⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1898⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1898⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1898⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1898]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1898) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 234) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 234) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 234) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 42) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 42) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexLeft modelLeaf59Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1898 := by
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

end Chunk2099

namespace Chunk2100

def targetRow : Rows := [2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 896]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1899⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1899⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1899⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1899⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1899⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1899⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1899]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1899) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 235) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 235) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 235) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 43) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 43) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexLeft modelLeaf59Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1899 := by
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

end Chunk2100

namespace Chunk2101

def targetRow : Rows := [2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 912]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1900⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1900⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1900⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1900⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 1900⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 10, 9, 11]⟩, 1900⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1900⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 1900⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 10, 8, 9, 11]⟩, 1900⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1900⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1900⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1900⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1900⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 1900⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 10, 9, 11]⟩, 1900⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1900⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1900]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1900) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 236) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 236) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 236) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 44) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 44) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexLeft modelLeaf59Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1900 := by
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

end Chunk2101

namespace Chunk2102

def targetRow : Rows := [2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 912]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 1900⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 10, 8, 9, 11]⟩, 1900⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1900]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1900) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 236) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 236) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 236) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 44) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 44) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexLeft modelLeaf59Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1900 := by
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

end Chunk2102

namespace Chunk2103

def targetRow : Rows := [2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 944]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1901⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1901⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1901⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1901⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 1901⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]⟩, 1901⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1901⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 10, 8, 9, 11]⟩, 1901⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 10, 8, 9, 11]⟩, 1901⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1901⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1901⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1901⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1901⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 1901⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]⟩, 1901⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1901⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1901]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1901) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 237) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 237) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 237) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 45) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 45) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexLeft modelLeaf59Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1901 := by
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

end Chunk2103

namespace Chunk2104

def targetRow : Rows := [2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 944]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 10, 8, 9, 11]⟩, 1901⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 10, 8, 9, 11]⟩, 1901⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1901]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1901) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 237) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 237) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 237) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 45) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 45) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexLeft modelLeaf59Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1901 := by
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

end Chunk2104

namespace Chunk2105

def targetRow : Rows := [2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1008]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1008], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1902⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1902⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1776], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1902⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1008], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1902⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1902⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1776], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1902⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1902]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1902) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 238) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 238) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 238) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 46) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 46) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexLeft modelLeaf59Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1902 := by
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

end Chunk2105

namespace Chunk2106

def targetRow : Rows := [2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1792]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1903⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1903⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1903]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1903) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 239) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 239) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 239) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 47) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 47) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexLeft modelLeaf59Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1903 := by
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

end Chunk2106

namespace Chunk2107

def targetRow : Rows := [2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1808]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1904⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1904⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1904⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1904⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1904⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1904⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1904]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1904) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 240) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 240) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 240) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 48) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 48) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexLeft modelLeaf59Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1904 := by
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

end Chunk2107

namespace Chunk2108

def targetRow : Rows := [2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1840]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1905⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1905⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1905⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1905⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1905⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1905⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1905]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1905) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 241) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 241) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 241) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 49) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 49) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexLeft modelLeaf59Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1905 := by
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

end Chunk2108

namespace Chunk2109

def targetRow : Rows := [2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1904]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1904], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1906⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1904], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1906⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1906]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1906) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 242) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 242) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 242) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 50) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 50) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexLeft modelLeaf59Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1906 := by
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

end Chunk2109

namespace Chunk2110

def targetRow : Rows := [2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1920]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1907⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1907⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1907]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1907) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 243) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 243) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 243) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 51) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 51) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexLeft modelLeaf59Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1907 := by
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

end Chunk2110

namespace Chunk2111

def targetRow : Rows := [2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1936]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1936], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1908⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1908⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1908⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1936], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1908⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1908⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1908⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1908]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1908) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 244) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 244) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 244) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 52) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 52) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexLeft modelLeaf59Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1908 := by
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

end Chunk2111

#print axioms Chunk2088.target_located
#print axioms Chunk2088.route_verified
#print axioms Chunk2089.target_located
#print axioms Chunk2089.route_verified
#print axioms Chunk2090.target_located
#print axioms Chunk2090.route_verified
#print axioms Chunk2091.target_located
#print axioms Chunk2091.route_verified
#print axioms Chunk2092.target_located
#print axioms Chunk2092.route_verified
#print axioms Chunk2093.target_located
#print axioms Chunk2093.route_verified
#print axioms Chunk2094.target_located
#print axioms Chunk2094.route_verified
#print axioms Chunk2095.target_located
#print axioms Chunk2095.route_verified
#print axioms Chunk2096.target_located
#print axioms Chunk2096.route_verified
#print axioms Chunk2097.target_located
#print axioms Chunk2097.route_verified
#print axioms Chunk2098.target_located
#print axioms Chunk2098.route_verified
#print axioms Chunk2099.target_located
#print axioms Chunk2099.route_verified
#print axioms Chunk2100.target_located
#print axioms Chunk2100.route_verified
#print axioms Chunk2101.target_located
#print axioms Chunk2101.route_verified
#print axioms Chunk2102.target_located
#print axioms Chunk2102.route_verified
#print axioms Chunk2103.target_located
#print axioms Chunk2103.route_verified
#print axioms Chunk2104.target_located
#print axioms Chunk2104.route_verified
#print axioms Chunk2105.target_located
#print axioms Chunk2105.route_verified
#print axioms Chunk2106.target_located
#print axioms Chunk2106.route_verified
#print axioms Chunk2107.target_located
#print axioms Chunk2107.route_verified
#print axioms Chunk2108.target_located
#print axioms Chunk2108.route_verified
#print axioms Chunk2109.target_located
#print axioms Chunk2109.route_verified
#print axioms Chunk2110.target_located
#print axioms Chunk2110.route_verified
#print axioms Chunk2111.target_located
#print axioms Chunk2111.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
