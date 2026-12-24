module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk2784

def targetRow : Rows := [2040, 4072, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 1760]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4072, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2497⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4072, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2497⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2040, 4072, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2497⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2040, 4072, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2497⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2497]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2497) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 833) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 1) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexLeft modelSplit78_84Length (i := 1) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 1) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2497 := by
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

end Chunk2784

namespace Chunk2785

def targetRow : Rows := [2040, 4072, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 1768]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4072, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 1768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2498⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4072, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 1896], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2498⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2040, 4072, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 1960], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2498⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2040, 4072, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 1992], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2498⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2498]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2498) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 834) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 2) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexLeft modelSplit78_84Length (i := 2) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 2) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2498 := by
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

end Chunk2785

namespace Chunk2786

def targetRow : Rows := [2040, 4072, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 2016]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4072, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 2016], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2499⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2499]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2499) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 835) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 3) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexLeft modelSplit78_84Length (i := 3) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 3) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2499 := by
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

end Chunk2786

namespace Chunk2787

def targetRow : Rows := [2040, 4072, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4072, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2500⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4072, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2500⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4072, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2500⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4072, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2500⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2500]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2500) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 836) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 4) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexLeft modelSplit78_84Length (i := 4) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 4) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2500 := by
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

end Chunk2787

namespace Chunk2788

def targetRow : Rows := [2040, 4072, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4072, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2501⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4072, 4080, 1536, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2501⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2501]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2501) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 837) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 5) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexLeft modelSplit78_84Length (i := 5) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 5) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2501 := by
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

end Chunk2788

namespace Chunk2789

def targetRow : Rows := [2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2502⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2502⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2502]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2502) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 838) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 6) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexLeft modelSplit78_84Length (i := 6) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 6) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2502 := by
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

end Chunk2789

namespace Chunk2790

def targetRow : Rows := [2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2503⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2503⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2503]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2503) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 839) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 7) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexLeft modelSplit78_84Length (i := 7) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 7) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2503 := by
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

end Chunk2790

namespace Chunk2791

def targetRow : Rows := [2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2504⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2504⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2504⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2504⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2504⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2504⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2504⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2504⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2504]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2504) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 840) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 8) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexLeft modelSplit78_84Length (i := 8) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 8) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2504 := by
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

end Chunk2791

namespace Chunk2792

def targetRow : Rows := [2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2505⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2505⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2505⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2505⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2505⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2505⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2505⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2505⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2505]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2505) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 841) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 9) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexLeft modelSplit78_84Length (i := 9) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 9) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2505 := by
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

end Chunk2792

namespace Chunk2793

def targetRow : Rows := [2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 96]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2506⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2506⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2506⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2506⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 2506⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 2506⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2506⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2506⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2506⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2506⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 2506⟩, #v[1, 0, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 2506⟩, #v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2506]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2506) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 842) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 10) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexLeft modelSplit78_84Length (i := 10) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 10) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2506 := by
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

end Chunk2793

namespace Chunk2794

def targetRow : Rows := [2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2507⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2507⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2507⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2507⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 2507⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 2507⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2507⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2507⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2507⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2507⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 2507⟩, #v[1, 0, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 2507⟩, #v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2507]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2507) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 843) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 11) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexLeft modelSplit78_84Length (i := 11) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 11) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2507 := by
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

end Chunk2794

namespace Chunk2795

def targetRow : Rows := [2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 224]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2508⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2508⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2508⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2508⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2508⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2508⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2508⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2508⟩, #v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2508]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2508) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 844) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 12) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexLeft modelSplit78_84Length (i := 12) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 12) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2508 := by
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

end Chunk2795

namespace Chunk2796

def targetRow : Rows := [2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2509⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2509⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2509⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2509⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2509⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2509⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2509⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2509⟩, #v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2509]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2509) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 845) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 13) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexLeft modelSplit78_84Length (i := 13) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 13) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2509 := by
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

end Chunk2796

namespace Chunk2797

def targetRow : Rows := [2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 480]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2510⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2510⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2510]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2510) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 846) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 14) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexLeft modelSplit78_84Length (i := 14) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 14) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2510 := by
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

end Chunk2797

namespace Chunk2798

def targetRow : Rows := [2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 496]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2511⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2511⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2511]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2511) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 847) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 15) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexLeft modelSplit78_84Length (i := 15) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 15) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2511 := by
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

end Chunk2798

namespace Chunk2799

def targetRow : Rows := [2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2512⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2512⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2512⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2512⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2512]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2512) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 848) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 16) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexLeft modelSplit78_84Length (i := 16) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 16) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2512 := by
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

end Chunk2799

namespace Chunk2800

def targetRow : Rows := [2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 528]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2513⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2513⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2513⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2513⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2513]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2513) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 849) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 17) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexLeft modelSplit78_84Length (i := 17) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 17) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2513 := by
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

end Chunk2800

namespace Chunk2801

def targetRow : Rows := [2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 544]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2514⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2514⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2514⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2514⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2514⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 2514⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 10, 9, 11]⟩, 2514⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 10, 9, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 10, 9, 11]⟩, 2514⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2514⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2514⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2514⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2514⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2514⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 2514⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 10, 9, 11]⟩, 2514⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 10, 9, 11]⟩, 2514⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2514]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2514) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 850) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 18) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexLeft modelSplit78_84Length (i := 18) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 18) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2514 := by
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

end Chunk2801

namespace Chunk2802

def targetRow : Rows := [2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 560]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2515⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2515⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2515⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2515⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2515⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 2515⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 10, 9, 11]⟩, 2515⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 10, 9, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 10, 9, 11]⟩, 2515⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2515⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2515⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2515⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 2515⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2515⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 2515⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 10, 9, 11]⟩, 2515⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 10, 9, 11]⟩, 2515⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2515]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2515) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 851) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 19) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexLeft modelSplit78_84Length (i := 19) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 19) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2515 := by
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

end Chunk2802

namespace Chunk2803

def targetRow : Rows := [2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 608]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 2516⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2516⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 2516⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 10, 9, 11]⟩, 2516⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 10, 9, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 10, 9, 11]⟩, 2516⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 10, 9, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 10, 9, 11]⟩, 2516⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 10, 9, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 10, 9, 11]⟩, 2516⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2516⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2516⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2516⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2516⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2516]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2516) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 852) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 20) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexLeft modelSplit78_84Length (i := 20) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 20) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2516 := by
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

end Chunk2803

namespace Chunk2804

def targetRow : Rows := [2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 608]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 2516⟩, #v[1, 0, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 2516⟩, #v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2516⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 2516⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 10, 9, 11]⟩, 2516⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 10, 9, 11]⟩, 2516⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[1, 0, 2, 3, 4, 7, 5, 8, 6, 10, 9, 11]⟩, 2516⟩, #v[1, 0, 2, 3, 4, 6, 8, 5, 7, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[1, 0, 2, 3, 4, 7, 8, 5, 6, 10, 9, 11]⟩, 2516⟩, #v[1, 0, 2, 3, 4, 7, 8, 5, 6, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2516]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2516) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 852) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 20) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexLeft modelSplit78_84Length (i := 20) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 20) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2516 := by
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

end Chunk2804

namespace Chunk2805

def targetRow : Rows := [2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 624]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2517⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2517⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2517⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2517⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 2517⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 2517⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2517⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 2517⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 10, 9, 11]⟩, 2517⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 10, 9, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 10, 9, 11]⟩, 2517⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 10, 9, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[0, 1, 2, 3, 4, 7, 5, 8, 6, 10, 9, 11]⟩, 2517⟩, #v[0, 1, 2, 3, 4, 6, 8, 5, 7, 10, 9, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[0, 1, 2, 3, 4, 7, 8, 5, 6, 10, 9, 11]⟩, 2517⟩, #v[0, 1, 2, 3, 4, 7, 8, 5, 6, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2517⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2517⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2517⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2517⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2517]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2517) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 853) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 21) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexLeft modelSplit78_84Length (i := 21) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 21) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2517 := by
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

end Chunk2805

namespace Chunk2806

def targetRow : Rows := [2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 624]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 10, 11]⟩, 2517⟩, #v[1, 0, 2, 3, 4, 6, 8, 5, 7, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 2517⟩, #v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2517⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 2517⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 10, 9, 11]⟩, 2517⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 10, 9, 11]⟩, 2517⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[1, 0, 2, 3, 4, 7, 5, 8, 6, 10, 9, 11]⟩, 2517⟩, #v[1, 0, 2, 3, 4, 6, 8, 5, 7, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[1, 0, 2, 3, 4, 7, 8, 5, 6, 10, 9, 11]⟩, 2517⟩, #v[1, 0, 2, 3, 4, 7, 8, 5, 6, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2517]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2517) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 853) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 21) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexLeft modelSplit78_84Length (i := 21) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 21) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2517 := by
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

end Chunk2806

namespace Chunk2807

def targetRow : Rows := [2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 736]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2518⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2518⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2518⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2518⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2518⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11]⟩, 2518⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 10, 9, 11]⟩, 2518⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 10, 9, 11]), (⟨[2040, 4088, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 10, 9, 11]⟩, 2518⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2518⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2518⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2518⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2518⟩, #v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2518⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11]⟩, 2518⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[1, 0, 2, 3, 4, 5, 8, 6, 7, 10, 9, 11]⟩, 2518⟩, #v[1, 0, 2, 3, 4, 5, 7, 8, 6, 10, 9, 11]), (⟨[4088, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[1, 0, 2, 3, 4, 8, 5, 6, 7, 10, 9, 11]⟩, 2518⟩, #v[1, 0, 2, 3, 4, 6, 7, 8, 5, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2518]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2518) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 854) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 22) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexLeft modelSplit78_84Length (i := 22) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 22) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexLeft modelLeaf78Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2518 := by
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

end Chunk2807

#print axioms Chunk2784.target_located
#print axioms Chunk2784.route_verified
#print axioms Chunk2785.target_located
#print axioms Chunk2785.route_verified
#print axioms Chunk2786.target_located
#print axioms Chunk2786.route_verified
#print axioms Chunk2787.target_located
#print axioms Chunk2787.route_verified
#print axioms Chunk2788.target_located
#print axioms Chunk2788.route_verified
#print axioms Chunk2789.target_located
#print axioms Chunk2789.route_verified
#print axioms Chunk2790.target_located
#print axioms Chunk2790.route_verified
#print axioms Chunk2791.target_located
#print axioms Chunk2791.route_verified
#print axioms Chunk2792.target_located
#print axioms Chunk2792.route_verified
#print axioms Chunk2793.target_located
#print axioms Chunk2793.route_verified
#print axioms Chunk2794.target_located
#print axioms Chunk2794.route_verified
#print axioms Chunk2795.target_located
#print axioms Chunk2795.route_verified
#print axioms Chunk2796.target_located
#print axioms Chunk2796.route_verified
#print axioms Chunk2797.target_located
#print axioms Chunk2797.route_verified
#print axioms Chunk2798.target_located
#print axioms Chunk2798.route_verified
#print axioms Chunk2799.target_located
#print axioms Chunk2799.route_verified
#print axioms Chunk2800.target_located
#print axioms Chunk2800.route_verified
#print axioms Chunk2801.target_located
#print axioms Chunk2801.route_verified
#print axioms Chunk2802.target_located
#print axioms Chunk2802.route_verified
#print axioms Chunk2803.target_located
#print axioms Chunk2803.route_verified
#print axioms Chunk2804.target_located
#print axioms Chunk2804.route_verified
#print axioms Chunk2805.target_located
#print axioms Chunk2805.route_verified
#print axioms Chunk2806.target_located
#print axioms Chunk2806.route_verified
#print axioms Chunk2807.target_located
#print axioms Chunk2807.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
