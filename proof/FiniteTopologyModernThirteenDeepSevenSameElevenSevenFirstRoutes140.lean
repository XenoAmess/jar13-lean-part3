module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk3360

def targetRow : Rows := [4080, 4080, 1504, 3584, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 1504, 3584, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3045⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3045]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3045) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1381) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 549) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 133) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexRight modelSplit91_94Length (i := 133) (by decide)]
  unfold modelSplit94_97
  rw [modelIndexRight modelLeaf94Length (i := 37) (by decide)]
  unfold modelSplit95_97
  rw [modelIndexLeft modelLeaf95Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3045 := by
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

end Chunk3360

namespace Chunk3361

def targetRow : Rows := [4080, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3046⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 3046⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 3046⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 3046⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 3046⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3046]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3046) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1382) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 550) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 134) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexRight modelSplit91_94Length (i := 134) (by decide)]
  unfold modelSplit94_97
  rw [modelIndexRight modelLeaf94Length (i := 38) (by decide)]
  unfold modelSplit95_97
  rw [modelIndexLeft modelLeaf95Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3046 := by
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

end Chunk3361

namespace Chunk3362

def targetRow : Rows := [4080, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3047⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3047]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3047) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1383) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 551) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 135) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexRight modelSplit91_94Length (i := 135) (by decide)]
  unfold modelSplit94_97
  rw [modelIndexRight modelLeaf94Length (i := 39) (by decide)]
  unfold modelSplit95_97
  rw [modelIndexLeft modelLeaf95Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3047 := by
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

end Chunk3362

namespace Chunk3363

def targetRow : Rows := [4080, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 1520, 1536, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3048⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3048]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3048) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1384) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 552) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 136) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexRight modelSplit91_94Length (i := 136) (by decide)]
  unfold modelSplit94_97
  rw [modelIndexRight modelLeaf94Length (i := 40) (by decide)]
  unfold modelSplit95_97
  rw [modelIndexLeft modelLeaf95Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3048 := by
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

end Chunk3363

namespace Chunk3364

def targetRow : Rows := [4080, 4080, 1520, 3584, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 1520, 3584, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3049⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 1520, 3584, 0, 0, 0, 0, 0, 2048, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 10, 9]⟩, 3049⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 10, 9])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3049]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3049) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1385) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 553) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 137) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexRight modelSplit91_94Length (i := 137) (by decide)]
  unfold modelSplit94_97
  rw [modelIndexRight modelLeaf94Length (i := 41) (by decide)]
  unfold modelSplit95_97
  rw [modelIndexLeft modelLeaf95Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3049 := by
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

end Chunk3364

namespace Chunk3365

def targetRow : Rows := [4080, 4080, 1520, 3584, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 1520, 3584, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3050⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3050]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3050) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1386) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 554) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 138) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexRight modelSplit91_94Length (i := 138) (by decide)]
  unfold modelSplit94_97
  rw [modelIndexRight modelLeaf94Length (i := 42) (by decide)]
  unfold modelSplit95_97
  rw [modelIndexLeft modelLeaf95Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3050 := by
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

end Chunk3365

namespace Chunk3366

def targetRow : Rows := [4080, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3051⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 1632, 1920, 2048, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4]⟩, 3051⟩, #v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3051]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3051) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1387) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 555) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 139) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexRight modelSplit91_94Length (i := 139) (by decide)]
  unfold modelSplit94_97
  rw [modelIndexRight modelLeaf94Length (i := 43) (by decide)]
  unfold modelSplit95_97
  rw [modelIndexLeft modelLeaf95Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3051 := by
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

end Chunk3366

namespace Chunk3367

def targetRow : Rows := [4080, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3052⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 3052⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 3052⟩, #v[0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[4080, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 3, 2, 4, 7, 8, 6, 5, 9, 10, 11]⟩, 3052⟩, #v[0, 1, 3, 2, 4, 8, 7, 5, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3052]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3052) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1388) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 556) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 140) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexRight modelSplit91_94Length (i := 140) (by decide)]
  unfold modelSplit94_97
  rw [modelIndexRight modelLeaf94Length (i := 44) (by decide)]
  unfold modelSplit95_97
  rw [modelIndexLeft modelLeaf95Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3052 := by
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

end Chunk3367

namespace Chunk3368

def targetRow : Rows := [4080, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3053⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 1632, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 3053⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3053]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3053) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1389) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 557) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 141) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexRight modelSplit91_94Length (i := 141) (by decide)]
  unfold modelSplit94_97
  rw [modelIndexRight modelLeaf94Length (i := 45) (by decide)]
  unfold modelSplit95_97
  rw [modelIndexLeft modelLeaf95Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3053 := by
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

end Chunk3368

namespace Chunk3369

def targetRow : Rows := [4080, 4080, 1632, 3968, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 1632, 3968, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3054⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 1632, 3968, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 3054⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 4080, 1632, 3968, 0, 0, 0, 0, 2048, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 11, 9, 10, 7]⟩, 3054⟩, #v[0, 1, 2, 3, 4, 5, 6, 11, 7, 9, 10, 8]), (⟨[4080, 4080, 1632, 3968, 0, 0, 0, 2048, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 7]⟩, 3054⟩, #v[0, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 7]), (⟨[4080, 4080, 3680, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 3054⟩, #v[0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[4080, 4080, 3680, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 3, 2, 4, 8, 7, 5, 6, 9, 10, 11]⟩, 3054⟩, #v[0, 1, 3, 2, 4, 7, 8, 6, 5, 9, 10, 11]), (⟨[4080, 4080, 3680, 1920, 0, 0, 2048, 0, 0, 0, 0, 0], ⟨#v[0, 1, 3, 2, 4, 8, 11, 5, 6, 9, 10, 7]⟩, 3054⟩, #v[0, 1, 3, 2, 4, 7, 8, 11, 5, 9, 10, 6]), (⟨[4080, 4080, 3680, 1920, 0, 2048, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 3, 2, 4, 11, 8, 5, 6, 9, 10, 7]⟩, 3054⟩, #v[0, 1, 3, 2, 4, 7, 8, 11, 6, 9, 10, 5])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3054]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3054) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1390) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 558) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 142) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexRight modelSplit91_94Length (i := 142) (by decide)]
  unfold modelSplit94_97
  rw [modelIndexRight modelLeaf94Length (i := 46) (by decide)]
  unfold modelSplit95_97
  rw [modelIndexLeft modelLeaf95Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3054 := by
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

end Chunk3369

namespace Chunk3370

def targetRow : Rows := [4080, 4080, 1632, 3968, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 1632, 3968, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3055⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 1632, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 3055⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 4080, 3680, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]⟩, 3055⟩, #v[0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]), (⟨[4080, 4080, 3680, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 3, 2, 4, 7, 8, 5, 6, 10, 9, 11]⟩, 3055⟩, #v[0, 1, 3, 2, 4, 7, 8, 5, 6, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3055]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3055) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1391) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 559) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 143) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexRight modelSplit91_94Length (i := 143) (by decide)]
  unfold modelSplit94_97
  rw [modelIndexRight modelLeaf94Length (i := 47) (by decide)]
  unfold modelSplit95_97
  rw [modelIndexLeft modelLeaf95Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3055 := by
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

end Chunk3370

namespace Chunk3371

def targetRow : Rows := [4080, 4080, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3056⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 3056⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 3056⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3056]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3056) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1392) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 560) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 144) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexRight modelSplit91_94Length (i := 144) (by decide)]
  unfold modelSplit94_97
  rw [modelIndexRight modelLeaf94Length (i := 48) (by decide)]
  unfold modelSplit95_97
  rw [modelIndexLeft modelLeaf95Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3056 := by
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

end Chunk3371

namespace Chunk3372

def targetRow : Rows := [4080, 4080, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3057⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 3057⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3057]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3057) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1393) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 561) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 145) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexRight modelSplit91_94Length (i := 145) (by decide)]
  unfold modelSplit94_97
  rw [modelIndexRight modelLeaf94Length (i := 49) (by decide)]
  unfold modelSplit95_97
  rw [modelIndexLeft modelLeaf95Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3057 := by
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

end Chunk3372

namespace Chunk3373

def targetRow : Rows := [4080, 4080, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3058⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 1648, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 3058⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3058]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3058) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1394) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 562) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 146) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexRight modelSplit91_94Length (i := 146) (by decide)]
  unfold modelSplit94_97
  rw [modelIndexRight modelLeaf94Length (i := 50) (by decide)]
  unfold modelSplit95_97
  rw [modelIndexLeft modelLeaf95Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3058 := by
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

end Chunk3373

namespace Chunk3374

def targetRow : Rows := [4080, 4080, 1648, 3968, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 1648, 3968, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3059⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 1648, 3968, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 3059⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 4080, 1648, 3968, 0, 0, 0, 0, 2048, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 11, 9, 10, 7]⟩, 3059⟩, #v[0, 1, 2, 3, 4, 5, 6, 11, 7, 9, 10, 8]), (⟨[4080, 4080, 1648, 3968, 0, 0, 0, 2048, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 7]⟩, 3059⟩, #v[0, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 7])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3059]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3059) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1395) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 563) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 147) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexRight modelSplit91_94Length (i := 147) (by decide)]
  unfold modelSplit94_97
  rw [modelIndexRight modelLeaf94Length (i := 51) (by decide)]
  unfold modelSplit95_97
  rw [modelIndexLeft modelLeaf95Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3059 := by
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

end Chunk3374

namespace Chunk3375

def targetRow : Rows := [4080, 4080, 1648, 3968, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 1648, 3968, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3060⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 1648, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 3060⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3060]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3060) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1396) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 564) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 148) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexRight modelSplit91_94Length (i := 148) (by decide)]
  unfold modelSplit94_97
  rw [modelIndexRight modelLeaf94Length (i := 52) (by decide)]
  unfold modelSplit95_97
  rw [modelIndexLeft modelLeaf95Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3060 := by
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

end Chunk3375

namespace Chunk3376

def targetRow : Rows := [4080, 4080, 1728, 1792, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 1728, 1792, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3061⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 1728, 1792, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 3061⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 1728, 1792, 0, 2048, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 5, 11, 6, 7, 8, 9, 10, 4]⟩, 3061⟩, #v[0, 1, 2, 3, 11, 4, 6, 7, 8, 9, 10, 5]), (⟨[4080, 4080, 1728, 1792, 2048, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4]⟩, 3061⟩, #v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3061]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3061) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1397) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 565) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 149) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexRight modelSplit91_94Length (i := 149) (by decide)]
  unfold modelSplit94_97
  rw [modelIndexRight modelLeaf94Length (i := 53) (by decide)]
  unfold modelSplit95_97
  rw [modelIndexLeft modelLeaf95Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3061 := by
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

end Chunk3376

namespace Chunk3377

def targetRow : Rows := [4080, 4080, 1728, 1792, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 1728, 1792, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3062⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 1728, 1792, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 3062⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3062]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3062) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1398) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 566) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 150) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexRight modelSplit91_94Length (i := 150) (by decide)]
  unfold modelSplit94_97
  rw [modelIndexRight modelLeaf94Length (i := 54) (by decide)]
  unfold modelSplit95_97
  rw [modelIndexLeft modelLeaf95Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3062 := by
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

end Chunk3377

namespace Chunk3378

def targetRow : Rows := [4080, 4080, 1728, 1792, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 1728, 1792, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3063⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3063]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3063) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1399) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 567) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 151) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexRight modelSplit91_94Length (i := 151) (by decide)]
  unfold modelSplit94_97
  rw [modelIndexRight modelLeaf94Length (i := 55) (by decide)]
  unfold modelSplit95_97
  rw [modelIndexLeft modelLeaf95Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3063 := by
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

end Chunk3378

namespace Chunk3379

def targetRow : Rows := [4080, 4080, 1728, 1792, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 1728, 1792, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3064⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 1728, 1792, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 3064⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3064]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3064) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1400) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 568) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 152) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexRight modelSplit91_94Length (i := 152) (by decide)]
  unfold modelSplit94_97
  rw [modelIndexRight modelLeaf94Length (i := 56) (by decide)]
  unfold modelSplit95_97
  rw [modelIndexLeft modelLeaf95Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3064 := by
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

end Chunk3379

namespace Chunk3380

def targetRow : Rows := [4080, 4080, 1728, 3840, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 1728, 3840, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3065⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 1728, 3840, 0, 0, 0, 0, 2048, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10, 8]⟩, 3065⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10, 8])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3065]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3065) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1401) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 569) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 153) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexRight modelSplit91_94Length (i := 153) (by decide)]
  unfold modelSplit94_97
  rw [modelIndexRight modelLeaf94Length (i := 57) (by decide)]
  unfold modelSplit95_97
  rw [modelIndexLeft modelLeaf95Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3065 := by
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

end Chunk3380

namespace Chunk3381

def targetRow : Rows := [4080, 4080, 1728, 3840, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 1728, 3840, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3066⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 1728, 3840, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 3066⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3066]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3066) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1402) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 570) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 154) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexRight modelSplit91_94Length (i := 154) (by decide)]
  unfold modelSplit94_97
  rw [modelIndexRight modelLeaf94Length (i := 58) (by decide)]
  unfold modelSplit95_97
  rw [modelIndexLeft modelLeaf95Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3066 := by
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

end Chunk3381

namespace Chunk3382

def targetRow : Rows := [4080, 4080, 1760, 1792, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 1760, 1792, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3067⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 1760, 1792, 2048, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4]⟩, 3067⟩, #v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3067]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3067) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1403) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 571) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 155) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexRight modelSplit91_94Length (i := 155) (by decide)]
  unfold modelSplit94_97
  rw [modelIndexRight modelLeaf94Length (i := 59) (by decide)]
  unfold modelSplit95_97
  rw [modelIndexLeft modelLeaf95Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3067 := by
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

end Chunk3382

namespace Chunk3383

def targetRow : Rows := [4080, 4080, 1760, 1792, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 1760, 1792, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3068⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 1760, 1792, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 3068⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 1760, 1792, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 3068⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3068]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3068) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1404) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 572) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexLeft modelSplit91_97Length (i := 156) (by decide)]
  unfold modelSplit91_97
  rw [modelIndexRight modelSplit91_94Length (i := 156) (by decide)]
  unfold modelSplit94_97
  rw [modelIndexRight modelLeaf94Length (i := 60) (by decide)]
  unfold modelSplit95_97
  rw [modelIndexLeft modelLeaf95Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3068 := by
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

end Chunk3383

#print axioms Chunk3360.target_located
#print axioms Chunk3360.route_verified
#print axioms Chunk3361.target_located
#print axioms Chunk3361.route_verified
#print axioms Chunk3362.target_located
#print axioms Chunk3362.route_verified
#print axioms Chunk3363.target_located
#print axioms Chunk3363.route_verified
#print axioms Chunk3364.target_located
#print axioms Chunk3364.route_verified
#print axioms Chunk3365.target_located
#print axioms Chunk3365.route_verified
#print axioms Chunk3366.target_located
#print axioms Chunk3366.route_verified
#print axioms Chunk3367.target_located
#print axioms Chunk3367.route_verified
#print axioms Chunk3368.target_located
#print axioms Chunk3368.route_verified
#print axioms Chunk3369.target_located
#print axioms Chunk3369.route_verified
#print axioms Chunk3370.target_located
#print axioms Chunk3370.route_verified
#print axioms Chunk3371.target_located
#print axioms Chunk3371.route_verified
#print axioms Chunk3372.target_located
#print axioms Chunk3372.route_verified
#print axioms Chunk3373.target_located
#print axioms Chunk3373.route_verified
#print axioms Chunk3374.target_located
#print axioms Chunk3374.route_verified
#print axioms Chunk3375.target_located
#print axioms Chunk3375.route_verified
#print axioms Chunk3376.target_located
#print axioms Chunk3376.route_verified
#print axioms Chunk3377.target_located
#print axioms Chunk3377.route_verified
#print axioms Chunk3378.target_located
#print axioms Chunk3378.route_verified
#print axioms Chunk3379.target_located
#print axioms Chunk3379.route_verified
#print axioms Chunk3380.target_located
#print axioms Chunk3380.route_verified
#print axioms Chunk3381.target_located
#print axioms Chunk3381.route_verified
#print axioms Chunk3382.target_located
#print axioms Chunk3382.route_verified
#print axioms Chunk3383.target_located
#print axioms Chunk3383.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
