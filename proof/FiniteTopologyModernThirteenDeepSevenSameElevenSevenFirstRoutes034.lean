module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0816

def targetRow : Rows := [2032, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 786⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 786⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[786]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 786) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 786) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 786) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 370) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 178) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexRight modelSplit22_24Length (i := 82) (by decide)]
  unfold modelSplit24_26
  rw [modelIndexLeft modelLeaf24Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 786 := by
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

end Chunk0816

namespace Chunk0817

def targetRow : Rows := [2032, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 787⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 787⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 787⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[787]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 787) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 787) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 787) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 371) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 179) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexRight modelSplit22_24Length (i := 83) (by decide)]
  unfold modelSplit24_26
  rw [modelIndexLeft modelLeaf24Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 787 := by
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

end Chunk0817

namespace Chunk0818

def targetRow : Rows := [2032, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1800]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1800], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 788⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1984, 3840, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 10, 3]⟩, 788⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 10, 3])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[788]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 788) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 788) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 788) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 372) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 180) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexRight modelSplit22_24Length (i := 84) (by decide)]
  unfold modelSplit24_26
  rw [modelIndexLeft modelLeaf24Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 788 := by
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

end Chunk0818

namespace Chunk0819

def targetRow : Rows := [2032, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1988]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 1988], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 789⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4032, 1792, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 789⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[789]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 789) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 789) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 789) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 373) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 181) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexRight modelSplit22_24Length (i := 85) (by decide)]
  unfold modelSplit24_26
  rw [modelIndexLeft modelLeaf24Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 789 := by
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

end Chunk0819

namespace Chunk0820

def targetRow : Rows := [2032, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 2033]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 2033], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 790⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 2034], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 790⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 2032], ⟨#v[1, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 790⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[4080, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0, 2032], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 790⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[790]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 790) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 790) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 790) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 374) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 182) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexRight modelSplit22_24Length (i := 86) (by decide)]
  unfold modelSplit24_26
  rw [modelIndexLeft modelLeaf24Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 790 := by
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

end Chunk0820

namespace Chunk0821

def targetRow : Rows := [2032, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 791⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 791⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[791]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 791) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 791) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 791) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 375) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 183) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexRight modelSplit22_24Length (i := 87) (by decide)]
  unfold modelSplit24_26
  rw [modelIndexLeft modelLeaf24Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 791 := by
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

end Chunk0821

namespace Chunk0822

def targetRow : Rows := [2032, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 792⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[792]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 792) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 792) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 792) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 376) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 184) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexRight modelSplit22_24Length (i := 88) (by decide)]
  unfold modelSplit24_26
  rw [modelIndexLeft modelLeaf24Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 792 := by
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

end Chunk0822

namespace Chunk0823

def targetRow : Rows := [2032, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 793⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 793⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 793⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 793⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[793]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 793) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 793) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 793) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 377) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 185) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexRight modelSplit22_24Length (i := 89) (by decide)]
  unfold modelSplit24_26
  rw [modelIndexLeft modelLeaf24Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 793 := by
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

end Chunk0823

namespace Chunk0824

def targetRow : Rows := [2032, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 1928]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 1928], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 794⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1984, 3968, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 10, 3]⟩, 794⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 10, 3])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[794]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 794) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 794) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 794) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 378) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 186) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexRight modelSplit22_24Length (i := 90) (by decide)]
  unfold modelSplit24_26
  rw [modelIndexLeft modelLeaf24Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 794 := by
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

end Chunk0824

namespace Chunk0825

def targetRow : Rows := [2032, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 1988]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 1988], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 795⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 4032, 1920, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 795⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[795]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 795) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 795) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 795) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 379) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 187) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexRight modelSplit22_24Length (i := 91) (by decide)]
  unfold modelSplit24_26
  rw [modelIndexLeft modelLeaf24Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 795 := by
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

end Chunk0825

namespace Chunk0826

def targetRow : Rows := [2032, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 2033]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 2033], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 796⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 2034], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 796⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 2032], ⟨#v[1, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 796⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[4080, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0, 2032], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 796⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[796]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 796) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 796) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 796) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 380) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 188) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexRight modelSplit22_24Length (i := 92) (by decide)]
  unfold modelSplit24_26
  rw [modelIndexLeft modelLeaf24Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 796 := by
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

end Chunk0826

namespace Chunk0827

def targetRow : Rows := [2032, 2032, 1984, 1984, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1984, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 797⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1984, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 797⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[797]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 797) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 797) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 797) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 381) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 189) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexRight modelSplit22_24Length (i := 93) (by decide)]
  unfold modelSplit24_26
  rw [modelIndexLeft modelLeaf24Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 797 := by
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

end Chunk0827

namespace Chunk0828

def targetRow : Rows := [2032, 2032, 1984, 1984, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1984, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 798⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1984, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 798⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 1984, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 798⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2032, 2032, 1984, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 798⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[2032, 2032, 1984, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 798⟩, #v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[798]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 798) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 798) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 798) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 382) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 190) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexRight modelSplit22_24Length (i := 94) (by decide)]
  unfold modelSplit24_26
  rw [modelIndexLeft modelLeaf24Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 798 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl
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

end Chunk0828

namespace Chunk0829

def targetRow : Rows := [2032, 2032, 1984, 1984, 0, 0, 0, 0, 0, 0, 0, 1988]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1984, 1984, 0, 0, 0, 0, 0, 0, 0, 1988], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 799⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1984, 1984, 0, 0, 0, 0, 0, 0, 0, 1992], ⟨#v[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 799⟩, #v[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1984, 4032, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[0, 1, 3, 11, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 799⟩, #v[0, 1, 11, 2, 4, 5, 6, 7, 8, 9, 10, 3]), (⟨[2032, 2032, 4032, 1984, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 799⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[799]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 799) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 799) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 799) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 383) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 191) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexRight modelSplit22_24Length (i := 95) (by decide)]
  unfold modelSplit24_26
  rw [modelIndexLeft modelLeaf24Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 799 := by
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

end Chunk0829

namespace Chunk0830

def targetRow : Rows := [2032, 2032, 1984, 1984, 0, 0, 0, 0, 0, 0, 0, 2033]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1984, 1984, 0, 0, 0, 0, 0, 0, 0, 2033], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 800⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1984, 1984, 0, 0, 0, 0, 0, 0, 0, 2034], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 800⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1984, 1984, 0, 0, 0, 0, 0, 0, 0, 2032], ⟨#v[1, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 800⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[4080, 2032, 1984, 1984, 0, 0, 0, 0, 0, 0, 0, 2032], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 800⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[800]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 800) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 800) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 800) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 384) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 192) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexRight modelSplit22_24Length (i := 96) (by decide)]
  unfold modelSplit24_26
  rw [modelIndexRight modelLeaf24Length (i := 32) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 800 := by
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

end Chunk0830

namespace Chunk0831

def targetRow : Rows := [2032, 2032, 1984, 3584, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1984, 3584, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 801⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[801]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 801) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 801) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 801) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 385) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 193) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexRight modelSplit22_24Length (i := 97) (by decide)]
  unfold modelSplit24_26
  rw [modelIndexRight modelLeaf24Length (i := 33) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 801 := by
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

end Chunk0831

namespace Chunk0832

def targetRow : Rows := [2032, 2032, 1984, 3584, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1984, 3584, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 802⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1984, 3584, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 802⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[802]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 802) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 802) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 802) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 386) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 194) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexRight modelSplit22_24Length (i := 98) (by decide)]
  unfold modelSplit24_26
  rw [modelIndexRight modelLeaf24Length (i := 34) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 802 := by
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

end Chunk0832

namespace Chunk0833

def targetRow : Rows := [2032, 2032, 1984, 3840, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1984, 3840, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 803⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[803]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 803) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 803) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 803) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 387) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 195) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexRight modelSplit22_24Length (i := 99) (by decide)]
  unfold modelSplit24_26
  rw [modelIndexRight modelLeaf24Length (i := 35) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 803 := by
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

end Chunk0833

namespace Chunk0834

def targetRow : Rows := [2032, 2032, 1984, 3840, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1984, 3840, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 804⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1984, 3840, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 804⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 1984, 3840, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 804⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[804]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 804) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 804) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 804) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 388) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 196) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexRight modelSplit22_24Length (i := 100) (by decide)]
  unfold modelSplit24_26
  rw [modelIndexRight modelLeaf24Length (i := 36) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 804 := by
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

end Chunk0834

namespace Chunk0835

def targetRow : Rows := [2032, 2032, 1984, 3840, 0, 0, 0, 0, 0, 0, 0, 768]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1984, 3840, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 805⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1984, 3840, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 805⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 1984, 3840, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 805⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[805]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 805) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 805) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 805) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 389) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 197) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexRight modelSplit22_24Length (i := 101) (by decide)]
  unfold modelSplit24_26
  rw [modelIndexRight modelLeaf24Length (i := 37) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 805 := by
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

end Chunk0835

namespace Chunk0836

def targetRow : Rows := [2032, 2032, 1984, 3968, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1984, 3968, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 806⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[806]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 806) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 806) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 806) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 390) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 198) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexRight modelSplit22_24Length (i := 102) (by decide)]
  unfold modelSplit24_26
  rw [modelIndexRight modelLeaf24Length (i := 38) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 806 := by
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

end Chunk0836

namespace Chunk0837

def targetRow : Rows := [2032, 2032, 1984, 3968, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1984, 3968, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 807⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1984, 3968, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 807⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 2032, 1984, 3968, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 807⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 2032, 1984, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 807⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[807]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 807) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 807) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 807) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 391) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 199) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexRight modelSplit22_24Length (i := 103) (by decide)]
  unfold modelSplit24_26
  rw [modelIndexRight modelLeaf24Length (i := 39) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 807 := by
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

end Chunk0837

namespace Chunk0838

def targetRow : Rows := [2032, 2032, 1984, 3968, 0, 0, 0, 0, 0, 0, 0, 384]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1984, 3968, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 808⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1984, 3968, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 808⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 1984, 3968, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 808⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 2032, 1984, 3968, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 808⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 1984, 3968, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 808⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 2032, 1984, 3968, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 808⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[808]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 808) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 808) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 808) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 392) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 200) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexRight modelSplit22_24Length (i := 104) (by decide)]
  unfold modelSplit24_26
  rw [modelIndexRight modelLeaf24Length (i := 40) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 808 := by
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

end Chunk0838

namespace Chunk0839

def targetRow : Rows := [2032, 2032, 1984, 3968, 0, 0, 0, 0, 0, 0, 0, 896]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1984, 3968, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 809⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1984, 3968, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 809⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 1984, 3968, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 809⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 2032, 1984, 3968, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 809⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[809]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 809) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 809) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 809) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 393) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 201) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexRight modelSplit22_24Length (i := 105) (by decide)]
  unfold modelSplit24_26
  rw [modelIndexRight modelLeaf24Length (i := 41) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 809 := by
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

end Chunk0839

#print axioms Chunk0816.target_located
#print axioms Chunk0816.route_verified
#print axioms Chunk0817.target_located
#print axioms Chunk0817.route_verified
#print axioms Chunk0818.target_located
#print axioms Chunk0818.route_verified
#print axioms Chunk0819.target_located
#print axioms Chunk0819.route_verified
#print axioms Chunk0820.target_located
#print axioms Chunk0820.route_verified
#print axioms Chunk0821.target_located
#print axioms Chunk0821.route_verified
#print axioms Chunk0822.target_located
#print axioms Chunk0822.route_verified
#print axioms Chunk0823.target_located
#print axioms Chunk0823.route_verified
#print axioms Chunk0824.target_located
#print axioms Chunk0824.route_verified
#print axioms Chunk0825.target_located
#print axioms Chunk0825.route_verified
#print axioms Chunk0826.target_located
#print axioms Chunk0826.route_verified
#print axioms Chunk0827.target_located
#print axioms Chunk0827.route_verified
#print axioms Chunk0828.target_located
#print axioms Chunk0828.route_verified
#print axioms Chunk0829.target_located
#print axioms Chunk0829.route_verified
#print axioms Chunk0830.target_located
#print axioms Chunk0830.route_verified
#print axioms Chunk0831.target_located
#print axioms Chunk0831.route_verified
#print axioms Chunk0832.target_located
#print axioms Chunk0832.route_verified
#print axioms Chunk0833.target_located
#print axioms Chunk0833.route_verified
#print axioms Chunk0834.target_located
#print axioms Chunk0834.route_verified
#print axioms Chunk0835.target_located
#print axioms Chunk0835.route_verified
#print axioms Chunk0836.target_located
#print axioms Chunk0836.route_verified
#print axioms Chunk0837.target_located
#print axioms Chunk0837.route_verified
#print axioms Chunk0838.target_located
#print axioms Chunk0838.route_verified
#print axioms Chunk0839.target_located
#print axioms Chunk0839.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
