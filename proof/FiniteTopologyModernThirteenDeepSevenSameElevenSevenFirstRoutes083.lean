module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk1992

def targetRow : Rows := [2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 192]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1799⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1799⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1799]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1799) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 135) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 135) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexLeft modelSplit52_58Length (i := 135) (by decide)]
  unfold modelSplit52_58
  rw [modelIndexRight modelSplit52_55Length (i := 135) (by decide)]
  unfold modelSplit55_58
  rw [modelIndexRight modelLeaf55Length (i := 39) (by decide)]
  unfold modelSplit56_58
  rw [modelIndexLeft modelLeaf56Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1799 := by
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

end Chunk1992

namespace Chunk1993

def targetRow : Rows := [2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 208]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1800⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1800⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1800⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1800⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1800]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1800) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 136) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 136) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexLeft modelSplit52_58Length (i := 136) (by decide)]
  unfold modelSplit52_58
  rw [modelIndexRight modelSplit52_55Length (i := 136) (by decide)]
  unfold modelSplit55_58
  rw [modelIndexRight modelLeaf55Length (i := 40) (by decide)]
  unfold modelSplit56_58
  rw [modelIndexLeft modelLeaf56Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1800 := by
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

end Chunk1993

namespace Chunk1994

def targetRow : Rows := [2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1801⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1801⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1801]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1801) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 137) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 137) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexLeft modelSplit52_58Length (i := 137) (by decide)]
  unfold modelSplit52_58
  rw [modelIndexRight modelSplit52_55Length (i := 137) (by decide)]
  unfold modelSplit55_58
  rw [modelIndexRight modelLeaf55Length (i := 41) (by decide)]
  unfold modelSplit56_58
  rw [modelIndexLeft modelLeaf56Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1801 := by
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

end Chunk1994

namespace Chunk1995

def targetRow : Rows := [2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1802⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1802⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1802⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1802⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1802⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1802⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1802]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1802) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 138) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 138) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexLeft modelSplit52_58Length (i := 138) (by decide)]
  unfold modelSplit52_58
  rw [modelIndexRight modelSplit52_55Length (i := 138) (by decide)]
  unfold modelSplit55_58
  rw [modelIndexRight modelLeaf55Length (i := 42) (by decide)]
  unfold modelSplit56_58
  rw [modelIndexLeft modelLeaf56Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1802 := by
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

end Chunk1995

namespace Chunk1996

def targetRow : Rows := [2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 272]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1803⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1803⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1803⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 1803⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1803⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 1803⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1803⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1803⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1803⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 1803⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1803⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 1803⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1803]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1803) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 139) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 139) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexLeft modelSplit52_58Length (i := 139) (by decide)]
  unfold modelSplit52_58
  rw [modelIndexRight modelSplit52_55Length (i := 139) (by decide)]
  unfold modelSplit55_58
  rw [modelIndexRight modelLeaf55Length (i := 43) (by decide)]
  unfold modelSplit56_58
  rw [modelIndexLeft modelLeaf56Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1803 := by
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

end Chunk1996

namespace Chunk1997

def targetRow : Rows := [2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 304]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1804⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1804⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1804⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1804⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1804⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1804⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1804]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1804) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 140) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 140) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexLeft modelSplit52_58Length (i := 140) (by decide)]
  unfold modelSplit52_58
  rw [modelIndexRight modelSplit52_55Length (i := 140) (by decide)]
  unfold modelSplit55_58
  rw [modelIndexRight modelLeaf55Length (i := 44) (by decide)]
  unfold modelSplit56_58
  rw [modelIndexLeft modelLeaf56Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1804 := by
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

end Chunk1997

namespace Chunk1998

def targetRow : Rows := [2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 320]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1805⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1805⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1805⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 1805⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1805⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 9, 10, 8, 11]⟩, 1805⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 10, 8, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1805⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1805⟩, #v[1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1805⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[1, 0, 3, 2, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 1805⟩, #v[1, 0, 3, 2, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1805⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[1, 0, 3, 2, 4, 5, 7, 6, 9, 10, 8, 11]⟩, 1805⟩, #v[1, 0, 3, 2, 4, 5, 7, 6, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1805]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1805) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 141) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 141) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexLeft modelSplit52_58Length (i := 141) (by decide)]
  unfold modelSplit52_58
  rw [modelIndexRight modelSplit52_55Length (i := 141) (by decide)]
  unfold modelSplit55_58
  rw [modelIndexRight modelLeaf55Length (i := 45) (by decide)]
  unfold modelSplit56_58
  rw [modelIndexLeft modelLeaf56Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1805 := by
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

end Chunk1998

namespace Chunk1999

def targetRow : Rows := [2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 336]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1806⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1806⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1806⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 1, 3, 2, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 1806⟩, #v[0, 1, 3, 2, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1806⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 1806⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 1806⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 1, 3, 2, 5, 4, 7, 6, 9, 8, 10, 11]⟩, 1806⟩, #v[0, 1, 3, 2, 5, 4, 7, 6, 9, 8, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1806⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 1806⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 9, 10, 8, 11]⟩, 1806⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 10, 8, 9, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 1, 3, 2, 5, 4, 7, 6, 9, 10, 8, 11]⟩, 1806⟩, #v[0, 1, 3, 2, 5, 4, 7, 6, 10, 8, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1806⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1806⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1806⟩, #v[1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[1, 0, 3, 2, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 1806⟩, #v[1, 0, 3, 2, 5, 4, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1806]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1806) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 142) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 142) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexLeft modelSplit52_58Length (i := 142) (by decide)]
  unfold modelSplit52_58
  rw [modelIndexRight modelSplit52_55Length (i := 142) (by decide)]
  unfold modelSplit55_58
  rw [modelIndexRight modelLeaf55Length (i := 46) (by decide)]
  unfold modelSplit56_58
  rw [modelIndexLeft modelLeaf56Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1806 := by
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

end Chunk1999

namespace Chunk2000

def targetRow : Rows := [2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 336]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1806⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 1806⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[1, 0, 3, 2, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 1806⟩, #v[1, 0, 3, 2, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 10, 11]⟩, 1806⟩, #v[1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1806⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 1806⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[1, 0, 3, 2, 4, 5, 7, 6, 9, 10, 8, 11]⟩, 1806⟩, #v[1, 0, 3, 2, 4, 5, 7, 6, 10, 8, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[1, 0, 3, 2, 5, 4, 7, 6, 9, 10, 8, 11]⟩, 1806⟩, #v[1, 0, 3, 2, 5, 4, 7, 6, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1806]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1806) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 142) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 142) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexLeft modelSplit52_58Length (i := 142) (by decide)]
  unfold modelSplit52_58
  rw [modelIndexRight modelSplit52_55Length (i := 142) (by decide)]
  unfold modelSplit55_58
  rw [modelIndexRight modelLeaf55Length (i := 46) (by decide)]
  unfold modelSplit56_58
  rw [modelIndexLeft modelLeaf56Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1806 := by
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

end Chunk2000

namespace Chunk2001

def targetRow : Rows := [2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 368]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1807⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1807⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1807⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 1807⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1807⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 9, 10, 8, 11]⟩, 1807⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 10, 8, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1807⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1807⟩, #v[1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1807⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[1, 0, 3, 2, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 1807⟩, #v[1, 0, 3, 2, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1807⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[1, 0, 3, 2, 4, 5, 7, 6, 9, 10, 8, 11]⟩, 1807⟩, #v[1, 0, 3, 2, 4, 5, 7, 6, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1807]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1807) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 143) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 143) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexLeft modelSplit52_58Length (i := 143) (by decide)]
  unfold modelSplit52_58
  rw [modelIndexRight modelSplit52_55Length (i := 143) (by decide)]
  unfold modelSplit55_58
  rw [modelIndexRight modelLeaf55Length (i := 47) (by decide)]
  unfold modelSplit56_58
  rw [modelIndexLeft modelLeaf56Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1807 := by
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

end Chunk2001

namespace Chunk2002

def targetRow : Rows := [2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 448]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1808⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1808⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1808⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1808⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1808⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1808⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1808]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1808) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 144) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 144) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexLeft modelSplit52_58Length (i := 144) (by decide)]
  unfold modelSplit52_58
  rw [modelIndexRight modelSplit52_55Length (i := 144) (by decide)]
  unfold modelSplit55_58
  rw [modelIndexRight modelLeaf55Length (i := 48) (by decide)]
  unfold modelSplit56_58
  rw [modelIndexLeft modelLeaf56Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1808 := by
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

end Chunk2002

namespace Chunk2003

def targetRow : Rows := [2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 464]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1809⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1809⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1809⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 1809⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1809⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 1809⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1809⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1809⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1809⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 1809⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1809⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 1809⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1809]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1809) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 145) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 145) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexLeft modelSplit52_58Length (i := 145) (by decide)]
  unfold modelSplit52_58
  rw [modelIndexRight modelSplit52_55Length (i := 145) (by decide)]
  unfold modelSplit55_58
  rw [modelIndexRight modelLeaf55Length (i := 49) (by decide)]
  unfold modelSplit56_58
  rw [modelIndexLeft modelLeaf56Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1809 := by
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

end Chunk2003

namespace Chunk2004

def targetRow : Rows := [2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 496]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1810⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1810⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1810⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1810⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1810⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1810⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1810]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1810) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 146) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 146) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexLeft modelSplit52_58Length (i := 146) (by decide)]
  unfold modelSplit52_58
  rw [modelIndexRight modelSplit52_55Length (i := 146) (by decide)]
  unfold modelSplit55_58
  rw [modelIndexRight modelLeaf55Length (i := 50) (by decide)]
  unfold modelSplit56_58
  rw [modelIndexLeft modelLeaf56Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1810 := by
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

end Chunk2004

namespace Chunk2005

def targetRow : Rows := [2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 768]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1811⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1811⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1811⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1811⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1811⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1811⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1811]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1811) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 147) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 147) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexLeft modelSplit52_58Length (i := 147) (by decide)]
  unfold modelSplit52_58
  rw [modelIndexRight modelSplit52_55Length (i := 147) (by decide)]
  unfold modelSplit55_58
  rw [modelIndexRight modelLeaf55Length (i := 51) (by decide)]
  unfold modelSplit56_58
  rw [modelIndexLeft modelLeaf56Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1811 := by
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

end Chunk2005

namespace Chunk2006

def targetRow : Rows := [2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 784]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1812⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1812⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1812⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 1812⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1812⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 1812⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1812⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1812⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1812⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 1812⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1812⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 1812⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1812]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1812) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 148) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 148) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexLeft modelSplit52_58Length (i := 148) (by decide)]
  unfold modelSplit52_58
  rw [modelIndexRight modelSplit52_55Length (i := 148) (by decide)]
  unfold modelSplit55_58
  rw [modelIndexRight modelLeaf55Length (i := 52) (by decide)]
  unfold modelSplit56_58
  rw [modelIndexLeft modelLeaf56Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1812 := by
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

end Chunk2006

namespace Chunk2007

def targetRow : Rows := [2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 816]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1813⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1813⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1813⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1813⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1813⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1813⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1813]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1813) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 149) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 149) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexLeft modelSplit52_58Length (i := 149) (by decide)]
  unfold modelSplit52_58
  rw [modelIndexRight modelSplit52_55Length (i := 149) (by decide)]
  unfold modelSplit55_58
  rw [modelIndexRight modelLeaf55Length (i := 53) (by decide)]
  unfold modelSplit56_58
  rw [modelIndexLeft modelLeaf56Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1813 := by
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

end Chunk2007

namespace Chunk2008

def targetRow : Rows := [2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 832]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1814⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1814⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1814⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 1814⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1814⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 10, 8, 9, 11]⟩, 1814⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 9, 10, 8, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1814⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1814⟩, #v[1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1814⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[1, 0, 3, 2, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 1814⟩, #v[1, 0, 3, 2, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1814⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[1, 0, 3, 2, 4, 5, 7, 6, 10, 8, 9, 11]⟩, 1814⟩, #v[1, 0, 3, 2, 4, 5, 7, 6, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1814]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1814) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 150) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 150) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexLeft modelSplit52_58Length (i := 150) (by decide)]
  unfold modelSplit52_58
  rw [modelIndexRight modelSplit52_55Length (i := 150) (by decide)]
  unfold modelSplit55_58
  rw [modelIndexRight modelLeaf55Length (i := 54) (by decide)]
  unfold modelSplit56_58
  rw [modelIndexLeft modelLeaf56Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1814 := by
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

end Chunk2008

namespace Chunk2009

def targetRow : Rows := [2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 848]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1815⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1815⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1815⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 1, 3, 2, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 1815⟩, #v[0, 1, 3, 2, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1815⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 1815⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 1815⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 1, 3, 2, 5, 4, 7, 6, 8, 10, 9, 11]⟩, 1815⟩, #v[0, 1, 3, 2, 5, 4, 7, 6, 8, 10, 9, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1815⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 1815⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 10, 8, 9, 11]⟩, 1815⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 9, 10, 8, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 1, 3, 2, 5, 4, 7, 6, 10, 8, 9, 11]⟩, 1815⟩, #v[0, 1, 3, 2, 5, 4, 7, 6, 9, 10, 8, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1815⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1815⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1815⟩, #v[1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[1, 0, 3, 2, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 1815⟩, #v[1, 0, 3, 2, 5, 4, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1815]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1815) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 151) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 151) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexLeft modelSplit52_58Length (i := 151) (by decide)]
  unfold modelSplit52_58
  rw [modelIndexRight modelSplit52_55Length (i := 151) (by decide)]
  unfold modelSplit55_58
  rw [modelIndexRight modelLeaf55Length (i := 55) (by decide)]
  unfold modelSplit56_58
  rw [modelIndexLeft modelLeaf56Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1815 := by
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

end Chunk2009

namespace Chunk2010

def targetRow : Rows := [2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 848]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1815⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 1815⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[1, 0, 3, 2, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 1815⟩, #v[1, 0, 3, 2, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[1, 0, 3, 2, 5, 4, 7, 6, 8, 10, 9, 11]⟩, 1815⟩, #v[1, 0, 3, 2, 5, 4, 7, 6, 8, 10, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1815⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 1815⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[1, 0, 3, 2, 4, 5, 7, 6, 10, 8, 9, 11]⟩, 1815⟩, #v[1, 0, 3, 2, 4, 5, 7, 6, 9, 10, 8, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[1, 0, 3, 2, 5, 4, 7, 6, 10, 8, 9, 11]⟩, 1815⟩, #v[1, 0, 3, 2, 5, 4, 7, 6, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1815]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1815) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 151) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 151) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexLeft modelSplit52_58Length (i := 151) (by decide)]
  unfold modelSplit52_58
  rw [modelIndexRight modelSplit52_55Length (i := 151) (by decide)]
  unfold modelSplit55_58
  rw [modelIndexRight modelLeaf55Length (i := 55) (by decide)]
  unfold modelSplit56_58
  rw [modelIndexLeft modelLeaf56Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1815 := by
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

end Chunk2010

namespace Chunk2011

def targetRow : Rows := [2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 880]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1816⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1816⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1816⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 1816⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1816⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 10, 8, 9, 11]⟩, 1816⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 9, 10, 8, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1816⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 1816⟩, #v[1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1816⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[1, 0, 3, 2, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 1816⟩, #v[1, 0, 3, 2, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1816⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[1, 0, 3, 2, 4, 5, 7, 6, 10, 8, 9, 11]⟩, 1816⟩, #v[1, 0, 3, 2, 4, 5, 7, 6, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1816]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1816) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 152) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 152) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexLeft modelSplit52_58Length (i := 152) (by decide)]
  unfold modelSplit52_58
  rw [modelIndexRight modelSplit52_55Length (i := 152) (by decide)]
  unfold modelSplit55_58
  rw [modelIndexRight modelLeaf55Length (i := 56) (by decide)]
  unfold modelSplit56_58
  rw [modelIndexLeft modelLeaf56Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1816 := by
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

end Chunk2011

namespace Chunk2012

def targetRow : Rows := [2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 960]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1817⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1817⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1817⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1817⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1817⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1817⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1817]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1817) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 153) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 153) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexLeft modelSplit52_58Length (i := 153) (by decide)]
  unfold modelSplit52_58
  rw [modelIndexRight modelSplit52_55Length (i := 153) (by decide)]
  unfold modelSplit55_58
  rw [modelIndexRight modelLeaf55Length (i := 57) (by decide)]
  unfold modelSplit56_58
  rw [modelIndexLeft modelLeaf56Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1817 := by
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

end Chunk2012

namespace Chunk2013

def targetRow : Rows := [2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 976]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1818⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1818⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1818⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 1818⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1818⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 1818⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1818⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1818⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1818⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 1818⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1818⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 1818⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1818]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1818) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 154) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 154) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexLeft modelSplit52_58Length (i := 154) (by decide)]
  unfold modelSplit52_58
  rw [modelIndexRight modelSplit52_55Length (i := 154) (by decide)]
  unfold modelSplit55_58
  rw [modelIndexRight modelLeaf55Length (i := 58) (by decide)]
  unfold modelSplit56_58
  rw [modelIndexLeft modelLeaf56Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1818 := by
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

end Chunk2013

namespace Chunk2014

def targetRow : Rows := [2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1008]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1008], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1819⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1819⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1776], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1819⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1008], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1819⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1819⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1776], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1819⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1819]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1819) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 155) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 155) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexLeft modelSplit52_58Length (i := 155) (by decide)]
  unfold modelSplit52_58
  rw [modelIndexRight modelSplit52_55Length (i := 155) (by decide)]
  unfold modelSplit55_58
  rw [modelIndexRight modelLeaf55Length (i := 59) (by decide)]
  unfold modelSplit56_58
  rw [modelIndexLeft modelLeaf56Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1819 := by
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

end Chunk2014

namespace Chunk2015

def targetRow : Rows := [2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1792]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1820⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1820⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1820]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1820) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 156) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 156) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexLeft modelSplit52_58Length (i := 156) (by decide)]
  unfold modelSplit52_58
  rw [modelIndexRight modelSplit52_55Length (i := 156) (by decide)]
  unfold modelSplit55_58
  rw [modelIndexRight modelLeaf55Length (i := 60) (by decide)]
  unfold modelSplit56_58
  rw [modelIndexLeft modelLeaf56Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1820 := by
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

end Chunk2015

#print axioms Chunk1992.target_located
#print axioms Chunk1992.route_verified
#print axioms Chunk1993.target_located
#print axioms Chunk1993.route_verified
#print axioms Chunk1994.target_located
#print axioms Chunk1994.route_verified
#print axioms Chunk1995.target_located
#print axioms Chunk1995.route_verified
#print axioms Chunk1996.target_located
#print axioms Chunk1996.route_verified
#print axioms Chunk1997.target_located
#print axioms Chunk1997.route_verified
#print axioms Chunk1998.target_located
#print axioms Chunk1998.route_verified
#print axioms Chunk1999.target_located
#print axioms Chunk1999.route_verified
#print axioms Chunk2000.target_located
#print axioms Chunk2000.route_verified
#print axioms Chunk2001.target_located
#print axioms Chunk2001.route_verified
#print axioms Chunk2002.target_located
#print axioms Chunk2002.route_verified
#print axioms Chunk2003.target_located
#print axioms Chunk2003.route_verified
#print axioms Chunk2004.target_located
#print axioms Chunk2004.route_verified
#print axioms Chunk2005.target_located
#print axioms Chunk2005.route_verified
#print axioms Chunk2006.target_located
#print axioms Chunk2006.route_verified
#print axioms Chunk2007.target_located
#print axioms Chunk2007.route_verified
#print axioms Chunk2008.target_located
#print axioms Chunk2008.route_verified
#print axioms Chunk2009.target_located
#print axioms Chunk2009.route_verified
#print axioms Chunk2010.target_located
#print axioms Chunk2010.route_verified
#print axioms Chunk2011.target_located
#print axioms Chunk2011.route_verified
#print axioms Chunk2012.target_located
#print axioms Chunk2012.route_verified
#print axioms Chunk2013.target_located
#print axioms Chunk2013.route_verified
#print axioms Chunk2014.target_located
#print axioms Chunk2014.route_verified
#print axioms Chunk2015.target_located
#print axioms Chunk2015.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
