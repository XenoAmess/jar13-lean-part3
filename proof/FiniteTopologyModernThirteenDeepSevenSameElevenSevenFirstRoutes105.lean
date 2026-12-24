module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk2520

def targetRow : Rows := [2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2257⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2257⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2257]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2257) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 593) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 593) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 177) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexRight modelSplit65_68Length (i := 177) (by decide)]
  unfold modelSplit68_71
  rw [modelIndexRight modelLeaf68Length (i := 81) (by decide)]
  unfold modelSplit69_71
  rw [modelIndexRight modelLeaf69Length (i := 49) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2257 := by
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

end Chunk2520

namespace Chunk2521

def targetRow : Rows := [2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2258⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2258⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2258⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 2258⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 2258⟩, #v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2258⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2258⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2258⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 2258⟩, #v[1, 0, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 2258⟩, #v[1, 0, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2258]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2258) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 594) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 594) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 178) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexRight modelSplit65_68Length (i := 178) (by decide)]
  unfold modelSplit68_71
  rw [modelIndexRight modelLeaf68Length (i := 82) (by decide)]
  unfold modelSplit69_71
  rw [modelIndexRight modelLeaf69Length (i := 50) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2258 := by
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

end Chunk2521

namespace Chunk2522

def targetRow : Rows := [2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 80]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2259⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2259⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2259⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 2259⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 2259⟩, #v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2259⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2259⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2259⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 2259⟩, #v[1, 0, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 2259⟩, #v[1, 0, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2259]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2259) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 595) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 595) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 179) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexRight modelSplit65_68Length (i := 179) (by decide)]
  unfold modelSplit68_71
  rw [modelIndexRight modelLeaf68Length (i := 83) (by decide)]
  unfold modelSplit69_71
  rw [modelIndexRight modelLeaf69Length (i := 51) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2259 := by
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

end Chunk2522

namespace Chunk2523

def targetRow : Rows := [2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 96]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2260⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2260⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2260⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 2260⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 2260⟩, #v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2260⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2260⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2260⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 2260⟩, #v[1, 0, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 2260⟩, #v[1, 0, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2260]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2260) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 596) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 596) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 180) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexRight modelSplit65_68Length (i := 180) (by decide)]
  unfold modelSplit68_71
  rw [modelIndexRight modelLeaf68Length (i := 84) (by decide)]
  unfold modelSplit69_71
  rw [modelIndexRight modelLeaf69Length (i := 52) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2260 := by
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

end Chunk2523

namespace Chunk2524

def targetRow : Rows := [2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2261⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2261⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2261⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 2261⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 2261⟩, #v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2261⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2261⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2261⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 2261⟩, #v[1, 0, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 2261⟩, #v[1, 0, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2261]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2261) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 597) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 597) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 181) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexRight modelSplit65_68Length (i := 181) (by decide)]
  unfold modelSplit68_71
  rw [modelIndexRight modelLeaf68Length (i := 85) (by decide)]
  unfold modelSplit69_71
  rw [modelIndexRight modelLeaf69Length (i := 53) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2261 := by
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

end Chunk2524

namespace Chunk2525

def targetRow : Rows := [2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 192]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2262⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2262⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2262⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 2262⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 2262⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 2262⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 2262⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7, 11]⟩, 2262⟩, #v[0, 1, 2, 3, 4, 5, 7, 10, 6, 8, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7, 11]⟩, 2262⟩, #v[0, 1, 2, 3, 4, 5, 8, 10, 6, 7, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11]⟩, 2262⟩, #v[0, 1, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2262⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2262⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2262⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 2262⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 2262⟩, #v[1, 0, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[1, 0, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 2262⟩, #v[1, 0, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2262]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2262) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 598) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 598) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 182) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexRight modelSplit65_68Length (i := 182) (by decide)]
  unfold modelSplit68_71
  rw [modelIndexRight modelLeaf68Length (i := 86) (by decide)]
  unfold modelSplit69_71
  rw [modelIndexRight modelLeaf69Length (i := 54) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2262 := by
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

end Chunk2525

namespace Chunk2526

def targetRow : Rows := [2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 192]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 2262⟩, #v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 9, 10, 7, 11]⟩, 2262⟩, #v[1, 0, 2, 3, 4, 5, 7, 10, 6, 8, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[1, 0, 2, 3, 4, 5, 8, 9, 6, 10, 7, 11]⟩, 2262⟩, #v[1, 0, 2, 3, 4, 5, 8, 10, 6, 7, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[1, 0, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11]⟩, 2262⟩, #v[1, 0, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2262]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2262) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 598) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 598) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 182) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexRight modelSplit65_68Length (i := 182) (by decide)]
  unfold modelSplit68_71
  rw [modelIndexRight modelLeaf68Length (i := 86) (by decide)]
  unfold modelSplit69_71
  rw [modelIndexRight modelLeaf69Length (i := 54) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2262 := by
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

end Chunk2526

namespace Chunk2527

def targetRow : Rows := [2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 208]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2263⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2263⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2263⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 2263⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 2263⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 2263⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 2263⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7, 11]⟩, 2263⟩, #v[0, 1, 2, 3, 4, 5, 7, 10, 6, 8, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7, 11]⟩, 2263⟩, #v[0, 1, 2, 3, 4, 5, 8, 10, 6, 7, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11]⟩, 2263⟩, #v[0, 1, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2263⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2263⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2263⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 2263⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 2263⟩, #v[1, 0, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[1, 0, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 2263⟩, #v[1, 0, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2263]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2263) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 599) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 599) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 183) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexRight modelSplit65_68Length (i := 183) (by decide)]
  unfold modelSplit68_71
  rw [modelIndexRight modelLeaf68Length (i := 87) (by decide)]
  unfold modelSplit69_71
  rw [modelIndexRight modelLeaf69Length (i := 55) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2263 := by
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

end Chunk2527

namespace Chunk2528

def targetRow : Rows := [2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 208]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 2263⟩, #v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 9, 10, 7, 11]⟩, 2263⟩, #v[1, 0, 2, 3, 4, 5, 7, 10, 6, 8, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[1, 0, 2, 3, 4, 5, 8, 9, 6, 10, 7, 11]⟩, 2263⟩, #v[1, 0, 2, 3, 4, 5, 8, 10, 6, 7, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[1, 0, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11]⟩, 2263⟩, #v[1, 0, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2263]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2263) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 599) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 599) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 183) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexRight modelSplit65_68Length (i := 183) (by decide)]
  unfold modelSplit68_71
  rw [modelIndexRight modelLeaf68Length (i := 87) (by decide)]
  unfold modelSplit69_71
  rw [modelIndexRight modelLeaf69Length (i := 55) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2263 := by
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

end Chunk2528

namespace Chunk2529

def targetRow : Rows := [2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 224]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2264⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2264⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2264⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 2264⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 2264⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 2264⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 2264⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7, 11]⟩, 2264⟩, #v[0, 1, 2, 3, 4, 5, 7, 10, 6, 8, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7, 11]⟩, 2264⟩, #v[0, 1, 2, 3, 4, 5, 8, 10, 6, 7, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11]⟩, 2264⟩, #v[0, 1, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2264⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2264⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2264⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 2264⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 2264⟩, #v[1, 0, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[1, 0, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 2264⟩, #v[1, 0, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2264]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2264) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 600) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 600) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 184) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexRight modelSplit65_68Length (i := 184) (by decide)]
  unfold modelSplit68_71
  rw [modelIndexRight modelLeaf68Length (i := 88) (by decide)]
  unfold modelSplit69_71
  rw [modelIndexRight modelLeaf69Length (i := 56) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2264 := by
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

end Chunk2529

namespace Chunk2530

def targetRow : Rows := [2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 224]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 2264⟩, #v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 9, 10, 7, 11]⟩, 2264⟩, #v[1, 0, 2, 3, 4, 5, 7, 10, 6, 8, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[1, 0, 2, 3, 4, 5, 8, 9, 6, 10, 7, 11]⟩, 2264⟩, #v[1, 0, 2, 3, 4, 5, 8, 10, 6, 7, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[1, 0, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11]⟩, 2264⟩, #v[1, 0, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2264]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2264) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 600) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 600) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 184) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexRight modelSplit65_68Length (i := 184) (by decide)]
  unfold modelSplit68_71
  rw [modelIndexRight modelLeaf68Length (i := 88) (by decide)]
  unfold modelSplit69_71
  rw [modelIndexRight modelLeaf69Length (i := 56) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2264 := by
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

end Chunk2530

namespace Chunk2531

def targetRow : Rows := [2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2265⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2265⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2265⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 2265⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 2265⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 2265⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 2265⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7, 11]⟩, 2265⟩, #v[0, 1, 2, 3, 4, 5, 7, 10, 6, 8, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7, 11]⟩, 2265⟩, #v[0, 1, 2, 3, 4, 5, 8, 10, 6, 7, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11]⟩, 2265⟩, #v[0, 1, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2265⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2265⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2265⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 2265⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 9, 7, 10, 11]⟩, 2265⟩, #v[1, 0, 2, 3, 4, 5, 7, 9, 6, 8, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[1, 0, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11]⟩, 2265⟩, #v[1, 0, 2, 3, 4, 5, 8, 9, 6, 7, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2265]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2265) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 601) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 601) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 185) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexRight modelSplit65_68Length (i := 185) (by decide)]
  unfold modelSplit68_71
  rw [modelIndexRight modelLeaf68Length (i := 89) (by decide)]
  unfold modelSplit69_71
  rw [modelIndexRight modelLeaf69Length (i := 57) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2265 := by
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

end Chunk2531

namespace Chunk2532

def targetRow : Rows := [2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 2265⟩, #v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 9, 10, 7, 11]⟩, 2265⟩, #v[1, 0, 2, 3, 4, 5, 7, 10, 6, 8, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[1, 0, 2, 3, 4, 5, 8, 9, 6, 10, 7, 11]⟩, 2265⟩, #v[1, 0, 2, 3, 4, 5, 8, 10, 6, 7, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[1, 0, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11]⟩, 2265⟩, #v[1, 0, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2265]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2265) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 601) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 601) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 185) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexRight modelSplit65_68Length (i := 185) (by decide)]
  unfold modelSplit68_71
  rw [modelIndexRight modelLeaf68Length (i := 89) (by decide)]
  unfold modelSplit69_71
  rw [modelIndexRight modelLeaf69Length (i := 57) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2265 := by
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

end Chunk2532

namespace Chunk2533

def targetRow : Rows := [2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 448]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2266⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2266⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 2266⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 2266⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 2266⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 2266⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 10, 8, 11]⟩, 2266⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 10, 6, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 2266⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 10, 7, 8, 11]⟩, 2266⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 10, 6, 8, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11]⟩, 2266⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2266⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2266⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 2266⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[1, 0, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 2266⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 2266⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 2266⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2266]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2266) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 602) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 602) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 186) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexRight modelSplit65_68Length (i := 186) (by decide)]
  unfold modelSplit68_71
  rw [modelIndexRight modelLeaf68Length (i := 90) (by decide)]
  unfold modelSplit69_71
  rw [modelIndexRight modelLeaf69Length (i := 58) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2266 := by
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

end Chunk2533

namespace Chunk2534

def targetRow : Rows := [2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 448]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[1, 0, 2, 3, 4, 5, 9, 6, 7, 10, 8, 11]⟩, 2266⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 10, 6, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 2266⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[1, 0, 2, 3, 4, 5, 9, 6, 10, 7, 8, 11]⟩, 2266⟩, #v[1, 0, 2, 3, 4, 5, 7, 9, 10, 6, 8, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[1, 0, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11]⟩, 2266⟩, #v[1, 0, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2266]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2266) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 602) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 602) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 186) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexRight modelSplit65_68Length (i := 186) (by decide)]
  unfold modelSplit68_71
  rw [modelIndexRight modelLeaf68Length (i := 90) (by decide)]
  unfold modelSplit69_71
  rw [modelIndexRight modelLeaf69Length (i := 58) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2266 := by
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

end Chunk2534

namespace Chunk2535

def targetRow : Rows := [2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 464]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2267⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2267⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 2267⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 2267⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 2267⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 2267⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 10, 8, 11]⟩, 2267⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 10, 6, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 2267⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 10, 7, 8, 11]⟩, 2267⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 10, 6, 8, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[0, 1, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11]⟩, 2267⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2267⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2267⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 2267⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[1, 0, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 2267⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 2267⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 2267⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2267]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2267) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 603) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 603) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 187) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexRight modelSplit65_68Length (i := 187) (by decide)]
  unfold modelSplit68_71
  rw [modelIndexRight modelLeaf68Length (i := 91) (by decide)]
  unfold modelSplit69_71
  rw [modelIndexRight modelLeaf69Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2267 := by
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

end Chunk2535

namespace Chunk2536

def targetRow : Rows := [2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 464]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[1, 0, 2, 3, 4, 5, 9, 6, 7, 10, 8, 11]⟩, 2267⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 10, 6, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 2267⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[1, 0, 2, 3, 4, 5, 9, 6, 10, 7, 8, 11]⟩, 2267⟩, #v[1, 0, 2, 3, 4, 5, 7, 9, 10, 6, 8, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[1, 0, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11]⟩, 2267⟩, #v[1, 0, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2267]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2267) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 603) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 603) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 187) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexRight modelSplit65_68Length (i := 187) (by decide)]
  unfold modelSplit68_71
  rw [modelIndexRight modelLeaf68Length (i := 91) (by decide)]
  unfold modelSplit69_71
  rw [modelIndexRight modelLeaf69Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2267 := by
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

end Chunk2536

namespace Chunk2537

def targetRow : Rows := [2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 480]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2268⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2268⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 2268⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 2268⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 2268⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 2268⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 10, 8, 11]⟩, 2268⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 10, 6, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 2268⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 10, 7, 8, 11]⟩, 2268⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 10, 6, 8, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 1, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11]⟩, 2268⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2268⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2268⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 2268⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[1, 0, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 2268⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 2268⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 2268⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2268]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2268) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 604) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 604) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 188) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexRight modelSplit65_68Length (i := 188) (by decide)]
  unfold modelSplit68_71
  rw [modelIndexRight modelLeaf68Length (i := 92) (by decide)]
  unfold modelSplit69_71
  rw [modelIndexRight modelLeaf69Length (i := 60) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2268 := by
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

end Chunk2537

namespace Chunk2538

def targetRow : Rows := [2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 480]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[1, 0, 2, 3, 4, 5, 9, 6, 7, 10, 8, 11]⟩, 2268⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 10, 6, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 2268⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[1, 0, 2, 3, 4, 5, 9, 6, 10, 7, 8, 11]⟩, 2268⟩, #v[1, 0, 2, 3, 4, 5, 7, 9, 10, 6, 8, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[1, 0, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11]⟩, 2268⟩, #v[1, 0, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2268]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2268) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 604) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 604) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 188) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexRight modelSplit65_68Length (i := 188) (by decide)]
  unfold modelSplit68_71
  rw [modelIndexRight modelLeaf68Length (i := 92) (by decide)]
  unfold modelSplit69_71
  rw [modelIndexRight modelLeaf69Length (i := 60) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2268 := by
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

end Chunk2538

namespace Chunk2539

def targetRow : Rows := [2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 496]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2269⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2269⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 2269⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 2269⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 2269⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 2269⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 7, 10, 8, 11]⟩, 2269⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 10, 6, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 2269⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[0, 1, 2, 3, 4, 5, 9, 6, 10, 7, 8, 11]⟩, 2269⟩, #v[0, 1, 2, 3, 4, 5, 7, 9, 10, 6, 8, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[0, 1, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11]⟩, 2269⟩, #v[0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2269⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2269⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 2269⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[1, 0, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]⟩, 2269⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 2269⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 2269⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2269]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2269) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 605) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 605) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 189) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexRight modelSplit65_68Length (i := 189) (by decide)]
  unfold modelSplit68_71
  rw [modelIndexRight modelLeaf68Length (i := 93) (by decide)]
  unfold modelSplit69_71
  rw [modelIndexRight modelLeaf69Length (i := 61) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2269 := by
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

end Chunk2539

namespace Chunk2540

def targetRow : Rows := [2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 496]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[1, 0, 2, 3, 4, 5, 9, 6, 7, 10, 8, 11]⟩, 2269⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 10, 6, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 2269⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[1, 0, 2, 3, 4, 5, 9, 6, 10, 7, 8, 11]⟩, 2269⟩, #v[1, 0, 2, 3, 4, 5, 7, 9, 10, 6, 8, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[1, 0, 2, 3, 4, 5, 9, 10, 6, 7, 8, 11]⟩, 2269⟩, #v[1, 0, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2269]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2269) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 605) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 605) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 189) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexRight modelSplit65_68Length (i := 189) (by decide)]
  unfold modelSplit68_71
  rw [modelIndexRight modelLeaf68Length (i := 93) (by decide)]
  unfold modelSplit69_71
  rw [modelIndexRight modelLeaf69Length (i := 61) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2269 := by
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

end Chunk2540

namespace Chunk2541

def targetRow : Rows := [2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 960]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2270⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2270⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 2270⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 2270⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩, 2270⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2270⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2270⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 2270⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 2270⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[1, 0, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩, 2270⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2270]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2270) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 606) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 606) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 190) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexRight modelSplit65_68Length (i := 190) (by decide)]
  unfold modelSplit68_71
  rw [modelIndexRight modelLeaf68Length (i := 94) (by decide)]
  unfold modelSplit69_71
  rw [modelIndexRight modelLeaf69Length (i := 62) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2270 := by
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

end Chunk2541

namespace Chunk2542

def targetRow : Rows := [2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 976]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2271⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2271⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 2271⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 2271⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1936], ⟨#v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩, 2271⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2271⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2271⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 2271⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 2271⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1936], ⟨#v[1, 0, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩, 2271⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2271]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2271) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 607) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 607) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexLeft modelSplit65_71Length (i := 191) (by decide)]
  unfold modelSplit65_71
  rw [modelIndexRight modelSplit65_68Length (i := 191) (by decide)]
  unfold modelSplit68_71
  rw [modelIndexRight modelLeaf68Length (i := 95) (by decide)]
  unfold modelSplit69_71
  rw [modelIndexRight modelLeaf69Length (i := 63) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2271 := by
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

end Chunk2542

namespace Chunk2543

def targetRow : Rows := [2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 992]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2272⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2272⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 2272⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 2272⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[2032, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩, 2272⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2272⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2272⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 2272⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 2272⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[1, 0, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩, 2272⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2272]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2272) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 608) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexRight modelSplit52_65Length (i := 608) (by decide)]
  unfold modelSplit65_78
  rw [modelIndexRight modelSplit65_71Length (i := 192) (by decide)]
  unfold modelSplit71_78
  rw [modelIndexLeft modelSplit71_74Length (i := 0) (by decide)]
  unfold modelSplit71_74
  rw [modelIndexLeft modelLeaf71Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2272 := by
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

end Chunk2543

#print axioms Chunk2520.target_located
#print axioms Chunk2520.route_verified
#print axioms Chunk2521.target_located
#print axioms Chunk2521.route_verified
#print axioms Chunk2522.target_located
#print axioms Chunk2522.route_verified
#print axioms Chunk2523.target_located
#print axioms Chunk2523.route_verified
#print axioms Chunk2524.target_located
#print axioms Chunk2524.route_verified
#print axioms Chunk2525.target_located
#print axioms Chunk2525.route_verified
#print axioms Chunk2526.target_located
#print axioms Chunk2526.route_verified
#print axioms Chunk2527.target_located
#print axioms Chunk2527.route_verified
#print axioms Chunk2528.target_located
#print axioms Chunk2528.route_verified
#print axioms Chunk2529.target_located
#print axioms Chunk2529.route_verified
#print axioms Chunk2530.target_located
#print axioms Chunk2530.route_verified
#print axioms Chunk2531.target_located
#print axioms Chunk2531.route_verified
#print axioms Chunk2532.target_located
#print axioms Chunk2532.route_verified
#print axioms Chunk2533.target_located
#print axioms Chunk2533.route_verified
#print axioms Chunk2534.target_located
#print axioms Chunk2534.route_verified
#print axioms Chunk2535.target_located
#print axioms Chunk2535.route_verified
#print axioms Chunk2536.target_located
#print axioms Chunk2536.route_verified
#print axioms Chunk2537.target_located
#print axioms Chunk2537.route_verified
#print axioms Chunk2538.target_located
#print axioms Chunk2538.route_verified
#print axioms Chunk2539.target_located
#print axioms Chunk2539.route_verified
#print axioms Chunk2540.target_located
#print axioms Chunk2540.route_verified
#print axioms Chunk2541.target_located
#print axioms Chunk2541.route_verified
#print axioms Chunk2542.target_located
#print axioms Chunk2542.route_verified
#print axioms Chunk2543.target_located
#print axioms Chunk2543.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
