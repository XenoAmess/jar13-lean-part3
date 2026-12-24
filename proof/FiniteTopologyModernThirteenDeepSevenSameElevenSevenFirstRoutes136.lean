module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk3264

def targetRow : Rows := [4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1840]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2951⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2951]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2951) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1287) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 455) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 39) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 39) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexRight modelLeaf91Length (i := 39) (by decide)]
  unfold modelSplit92_94
  rw [modelIndexLeft modelLeaf92Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2951 := by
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

end Chunk3264

namespace Chunk3265

def targetRow : Rows := [4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1856]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2952⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2952⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2952]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2952) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1288) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 456) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 40) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 40) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexRight modelLeaf91Length (i := 40) (by decide)]
  unfold modelSplit92_94
  rw [modelIndexLeft modelLeaf92Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2952 := by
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

end Chunk3265

namespace Chunk3266

def targetRow : Rows := [4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1872]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2953⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2953⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1936], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2953⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 2953⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2953]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2953) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1289) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 457) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 41) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 41) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexRight modelLeaf91Length (i := 41) (by decide)]
  unfold modelSplit92_94
  rw [modelIndexLeft modelLeaf92Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2953 := by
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

end Chunk3266

namespace Chunk3267

def targetRow : Rows := [4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1904]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1904], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2954⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1968], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2954⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2954]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2954) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1290) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 458) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 42) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 42) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexRight modelLeaf91Length (i := 42) (by decide)]
  unfold modelSplit92_94
  rw [modelIndexLeft modelLeaf92Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2954 := by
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

end Chunk3267

namespace Chunk3268

def targetRow : Rows := [4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1984]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2955⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2955]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2955) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1291) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 459) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 43) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 43) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexRight modelLeaf91Length (i := 43) (by decide)]
  unfold modelSplit92_94
  rw [modelIndexLeft modelLeaf92Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2955 := by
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

end Chunk3268

namespace Chunk3269

def targetRow : Rows := [4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 2000]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 2000], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2956⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 2016], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2956⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2956]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2956) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1292) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 460) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 44) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 44) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexRight modelLeaf91Length (i := 44) (by decide)]
  unfold modelSplit92_94
  rw [modelIndexLeft modelLeaf92Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2956 := by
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

end Chunk3269

namespace Chunk3270

def targetRow : Rows := [4080, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2957⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2957⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2957]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2957) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1293) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 461) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 45) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 45) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexRight modelLeaf91Length (i := 45) (by decide)]
  unfold modelSplit92_94
  rw [modelIndexLeft modelLeaf92Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2957 := by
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

end Chunk3270

namespace Chunk3271

def targetRow : Rows := [4080, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2958⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2958⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 1904, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 2958⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2958]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2958) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1294) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 462) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 46) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 46) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexRight modelLeaf91Length (i := 46) (by decide)]
  unfold modelSplit92_94
  rw [modelIndexLeft modelLeaf92Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2958 := by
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

end Chunk3271

namespace Chunk3272

def targetRow : Rows := [4080, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2959⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2959⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2959⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 2959⟩, #v[0, 2, 1, 3, 5, 4, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2959]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2959) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1295) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 463) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 47) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 47) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexRight modelLeaf91Length (i := 47) (by decide)]
  unfold modelSplit92_94
  rw [modelIndexLeft modelLeaf92Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2959 := by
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

end Chunk3272

namespace Chunk3273

def targetRow : Rows := [4080, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2960⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2960⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2960]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2960) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1296) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 464) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 48) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 48) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexRight modelLeaf91Length (i := 48) (by decide)]
  unfold modelSplit92_94
  rw [modelIndexLeft modelLeaf92Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2960 := by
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

end Chunk3273

namespace Chunk3274

def targetRow : Rows := [4080, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2961⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2961⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 1904, 4016, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 2961⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2961⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 2961⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[4080, 3952, 1968, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 9, 10, 8, 11]⟩, 2961⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2961]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2961) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1297) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 465) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 49) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 49) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexRight modelLeaf91Length (i := 49) (by decide)]
  unfold modelSplit92_94
  rw [modelIndexLeft modelLeaf92Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2961 := by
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

end Chunk3274

namespace Chunk3275

def targetRow : Rows := [4080, 1904, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1904, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2962⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1904, 4016, 4032, 0, 0, 0, 2048, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 7]⟩, 2962⟩, #v[0, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 7]), (⟨[4080, 3952, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2962⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 3952, 1968, 4032, 0, 0, 2048, 0, 0, 0, 0, 0], ⟨#v[0, 2, 1, 3, 4, 5, 11, 6, 8, 9, 10, 7]⟩, 2962⟩, #v[0, 2, 1, 3, 4, 5, 7, 11, 8, 9, 10, 6])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2962]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2962) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1298) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 466) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 50) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 50) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexRight modelLeaf91Length (i := 50) (by decide)]
  unfold modelSplit92_94
  rw [modelIndexLeft modelLeaf92Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2962 := by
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

end Chunk3275

namespace Chunk3276

def targetRow : Rows := [4080, 1904, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1904, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2963⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1904, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2963⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 1904, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 2963⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 3952, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2963⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 3952, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 2963⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[4080, 3952, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 9, 10, 8, 11]⟩, 2963⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2963]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2963) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1299) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 467) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 51) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 51) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexRight modelLeaf91Length (i := 51) (by decide)]
  unfold modelSplit92_94
  rw [modelIndexLeft modelLeaf92Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2963 := by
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

end Chunk3276

namespace Chunk3277

def targetRow : Rows := [4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2964⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2964]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2964) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1300) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 468) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 52) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 52) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexRight modelLeaf91Length (i := 52) (by decide)]
  unfold modelSplit92_94
  rw [modelIndexLeft modelLeaf92Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2964 := by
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

end Chunk3277

namespace Chunk3278

def targetRow : Rows := [4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2965⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2965⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2965⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2965]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2965) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1301) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 469) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 53) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 53) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexRight modelLeaf91Length (i := 53) (by decide)]
  unfold modelSplit92_94
  rw [modelIndexLeft modelLeaf92Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2965 := by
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

end Chunk3278

namespace Chunk3279

def targetRow : Rows := [4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2966⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2966⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2966⟩, #v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2966]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2966) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1302) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 470) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 54) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 54) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexRight modelLeaf91Length (i := 54) (by decide)]
  unfold modelSplit92_94
  rw [modelIndexLeft modelLeaf92Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2966 := by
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

end Chunk3279

namespace Chunk3280

def targetRow : Rows := [4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2967⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2967]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2967) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1303) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 471) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 55) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 55) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexRight modelLeaf91Length (i := 55) (by decide)]
  unfold modelSplit92_94
  rw [modelIndexLeft modelLeaf92Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2967 := by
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

end Chunk3280

namespace Chunk3281

def targetRow : Rows := [4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2968⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2968⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 2968⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 2968⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2968]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2968) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1304) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 472) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 56) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 56) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexRight modelLeaf91Length (i := 56) (by decide)]
  unfold modelSplit92_94
  rw [modelIndexLeft modelLeaf92Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2968 := by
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

end Chunk3281

namespace Chunk3282

def targetRow : Rows := [4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 144]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2969⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2969⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2969⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2969⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 1, 3, 2, 5, 4, 6, 8, 7, 9, 10, 11]⟩, 2969⟩, #v[0, 1, 3, 2, 5, 4, 6, 8, 7, 9, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 3, 1, 2, 5, 6, 4, 8, 7, 9, 10, 11]⟩, 2969⟩, #v[0, 2, 3, 1, 6, 4, 5, 8, 7, 9, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 2969⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 1, 3, 2, 5, 4, 6, 8, 9, 7, 10, 11]⟩, 2969⟩, #v[0, 1, 3, 2, 5, 4, 6, 9, 7, 8, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 3, 1, 2, 5, 6, 4, 8, 9, 7, 10, 11]⟩, 2969⟩, #v[0, 2, 3, 1, 6, 4, 5, 9, 7, 8, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 2969⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 1, 3, 2, 5, 4, 6, 8, 9, 10, 7, 11]⟩, 2969⟩, #v[0, 1, 3, 2, 5, 4, 6, 10, 7, 8, 9, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 3, 1, 2, 5, 6, 4, 8, 9, 10, 7, 11]⟩, 2969⟩, #v[0, 2, 3, 1, 6, 4, 5, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2969]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2969) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1305) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 473) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 57) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 57) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexRight modelLeaf91Length (i := 57) (by decide)]
  unfold modelSplit92_94
  rw [modelIndexLeft modelLeaf92Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2969 := by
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

end Chunk3282

namespace Chunk3283

def targetRow : Rows := [4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 176]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2970⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2970⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2970⟩, #v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2970⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[0, 2, 1, 3, 4, 6, 5, 8, 7, 9, 10, 11]⟩, 2970⟩, #v[0, 2, 1, 3, 4, 6, 5, 8, 7, 9, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 2, 3, 1, 6, 4, 5, 8, 7, 9, 10, 11]⟩, 2970⟩, #v[0, 3, 1, 2, 5, 6, 4, 8, 7, 9, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 2970⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[0, 2, 1, 3, 4, 6, 5, 8, 9, 7, 10, 11]⟩, 2970⟩, #v[0, 2, 1, 3, 4, 6, 5, 9, 7, 8, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[0, 2, 3, 1, 6, 4, 5, 8, 9, 7, 10, 11]⟩, 2970⟩, #v[0, 3, 1, 2, 5, 6, 4, 9, 7, 8, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 2970⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[0, 2, 1, 3, 4, 6, 5, 8, 9, 10, 7, 11]⟩, 2970⟩, #v[0, 2, 1, 3, 4, 6, 5, 10, 7, 8, 9, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[0, 2, 3, 1, 6, 4, 5, 8, 9, 10, 7, 11]⟩, 2970⟩, #v[0, 3, 1, 2, 5, 6, 4, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2970]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2970) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1306) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 474) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 58) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 58) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexRight modelLeaf91Length (i := 58) (by decide)]
  unfold modelSplit92_94
  rw [modelIndexLeft modelLeaf92Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2970 := by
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

end Chunk3283

namespace Chunk3284

def targetRow : Rows := [4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2971⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2971⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 2971⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 2971⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2971]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2971) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1307) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 475) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 59) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 59) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexRight modelLeaf91Length (i := 59) (by decide)]
  unfold modelSplit92_94
  rw [modelIndexLeft modelLeaf92Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2971 := by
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

end Chunk3284

namespace Chunk3285

def targetRow : Rows := [4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 384]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2972⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2972⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 2972⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 2972⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 2972⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 2972⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2972]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2972) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1308) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 476) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 60) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 60) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexRight modelLeaf91Length (i := 60) (by decide)]
  unfold modelSplit92_94
  rw [modelIndexLeft modelLeaf92Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2972 := by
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

end Chunk3285

namespace Chunk3286

def targetRow : Rows := [4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 400]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2973⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2973⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2973⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2973⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 2973⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 2973⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 2973⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 1, 3, 2, 5, 4, 6, 9, 7, 8, 10, 11]⟩, 2973⟩, #v[0, 1, 3, 2, 5, 4, 6, 8, 9, 7, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 3, 1, 2, 5, 6, 4, 9, 7, 8, 10, 11]⟩, 2973⟩, #v[0, 2, 3, 1, 6, 4, 5, 8, 9, 7, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 2973⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 2973⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 10, 8, 9, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 9, 10, 8, 11]⟩, 2973⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 10, 8, 9, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 2973⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 1, 3, 2, 5, 4, 6, 9, 7, 10, 8, 11]⟩, 2973⟩, #v[0, 1, 3, 2, 5, 4, 6, 8, 10, 7, 9, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 3, 1, 2, 5, 6, 4, 9, 7, 10, 8, 11]⟩, 2973⟩, #v[0, 2, 3, 1, 6, 4, 5, 8, 10, 7, 9, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 2973⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2973]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2973) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1309) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 477) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 61) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 61) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexRight modelLeaf91Length (i := 61) (by decide)]
  unfold modelSplit92_94
  rw [modelIndexLeft modelLeaf92Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2973 := by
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

end Chunk3286

namespace Chunk3287

def targetRow : Rows := [4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 400]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 3, 2, 5, 4, 6, 9, 10, 7, 8, 11]⟩, 2973⟩, #v[0, 1, 3, 2, 5, 4, 6, 9, 10, 7, 8, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 3, 1, 2, 5, 6, 4, 9, 10, 7, 8, 11]⟩, 2973⟩, #v[0, 2, 3, 1, 6, 4, 5, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2973]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2973) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1309) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 477) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 61) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexLeft modelSplit91_94Length (i := 61) (by decide)]
  unfold modelSplit91_94
  rw [modelIndexRight modelLeaf91Length (i := 61) (by decide)]
  unfold modelSplit92_94
  rw [modelIndexLeft modelLeaf92Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2973 := by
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

end Chunk3287

#print axioms Chunk3264.target_located
#print axioms Chunk3264.route_verified
#print axioms Chunk3265.target_located
#print axioms Chunk3265.route_verified
#print axioms Chunk3266.target_located
#print axioms Chunk3266.route_verified
#print axioms Chunk3267.target_located
#print axioms Chunk3267.route_verified
#print axioms Chunk3268.target_located
#print axioms Chunk3268.route_verified
#print axioms Chunk3269.target_located
#print axioms Chunk3269.route_verified
#print axioms Chunk3270.target_located
#print axioms Chunk3270.route_verified
#print axioms Chunk3271.target_located
#print axioms Chunk3271.route_verified
#print axioms Chunk3272.target_located
#print axioms Chunk3272.route_verified
#print axioms Chunk3273.target_located
#print axioms Chunk3273.route_verified
#print axioms Chunk3274.target_located
#print axioms Chunk3274.route_verified
#print axioms Chunk3275.target_located
#print axioms Chunk3275.route_verified
#print axioms Chunk3276.target_located
#print axioms Chunk3276.route_verified
#print axioms Chunk3277.target_located
#print axioms Chunk3277.route_verified
#print axioms Chunk3278.target_located
#print axioms Chunk3278.route_verified
#print axioms Chunk3279.target_located
#print axioms Chunk3279.route_verified
#print axioms Chunk3280.target_located
#print axioms Chunk3280.route_verified
#print axioms Chunk3281.target_located
#print axioms Chunk3281.route_verified
#print axioms Chunk3282.target_located
#print axioms Chunk3282.route_verified
#print axioms Chunk3283.target_located
#print axioms Chunk3283.route_verified
#print axioms Chunk3284.target_located
#print axioms Chunk3284.route_verified
#print axioms Chunk3285.target_located
#print axioms Chunk3285.route_verified
#print axioms Chunk3286.target_located
#print axioms Chunk3286.route_verified
#print axioms Chunk3287.target_located
#print axioms Chunk3287.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
