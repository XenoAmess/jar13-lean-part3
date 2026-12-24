module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk3456

def targetRow : Rows := [4080, 4080, 2016, 1920, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 2016, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3141⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2016, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 3141⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3141]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3141) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1477) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 645) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 229) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexLeft modelSplit97_100Length (i := 37) (by decide)]
  unfold modelSplit97_100
  rw [modelIndexRight modelLeaf97Length (i := 37) (by decide)]
  unfold modelSplit98_100
  rw [modelIndexLeft modelLeaf98Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3141 := by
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

end Chunk3456

namespace Chunk3457

def targetRow : Rows := [4080, 4080, 2016, 1920, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 2016, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3142⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2016, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 3142⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 4080, 2016, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 3142⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 4080, 2016, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 3142⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3142]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3142) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1478) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 646) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 230) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexLeft modelSplit97_100Length (i := 38) (by decide)]
  unfold modelSplit97_100
  rw [modelIndexRight modelLeaf97Length (i := 38) (by decide)]
  unfold modelSplit98_100
  rw [modelIndexLeft modelLeaf98Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3142 := by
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

end Chunk3457

namespace Chunk3458

def targetRow : Rows := [4080, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3143⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2016, 1984, 2048, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4]⟩, 3143⟩, #v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3143]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3143) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1479) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 647) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 231) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexLeft modelSplit97_100Length (i := 39) (by decide)]
  unfold modelSplit97_100
  rw [modelIndexRight modelLeaf97Length (i := 39) (by decide)]
  unfold modelSplit98_100
  rw [modelIndexLeft modelLeaf98Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3143 := by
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

end Chunk3458

namespace Chunk3459

def targetRow : Rows := [4080, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3144⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3144]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3144) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1480) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 648) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 232) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexLeft modelSplit97_100Length (i := 40) (by decide)]
  unfold modelSplit97_100
  rw [modelIndexRight modelLeaf97Length (i := 40) (by decide)]
  unfold modelSplit98_100
  rw [modelIndexLeft modelLeaf98Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3144 := by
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

end Chunk3459

namespace Chunk3460

def targetRow : Rows := [4080, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3145⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 3145⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 3145⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4080, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 3145⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[4080, 4080, 2016, 1984, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 3145⟩, #v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3145]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3145) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1481) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 649) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 233) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexLeft modelSplit97_100Length (i := 41) (by decide)]
  unfold modelSplit97_100
  rw [modelIndexRight modelLeaf97Length (i := 41) (by decide)]
  unfold modelSplit98_100
  rw [modelIndexLeft modelLeaf98Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3145 := by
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

end Chunk3460

namespace Chunk3461

def targetRow : Rows := [4080, 4080, 2016, 2016, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 2016, 2016, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3146⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2016, 2016, 2048, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4]⟩, 3146⟩, #v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3146]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3146) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1482) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 650) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 234) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexLeft modelSplit97_100Length (i := 42) (by decide)]
  unfold modelSplit97_100
  rw [modelIndexRight modelLeaf97Length (i := 42) (by decide)]
  unfold modelSplit98_100
  rw [modelIndexLeft modelLeaf98Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3146 := by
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

end Chunk3461

namespace Chunk3462

def targetRow : Rows := [4080, 4080, 2016, 2016, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 2016, 2016, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3147⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2016, 2016, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 3147⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2016, 2016, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 3147⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 2016, 2016, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 3147⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[4080, 4080, 2016, 2016, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 3147⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[4080, 4080, 2016, 2016, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5, 11]⟩, 3147⟩, #v[0, 1, 2, 3, 4, 10, 5, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3147]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3147) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1483) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 651) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 235) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexLeft modelSplit97_100Length (i := 43) (by decide)]
  unfold modelSplit97_100
  rw [modelIndexRight modelLeaf97Length (i := 43) (by decide)]
  unfold modelSplit98_100
  rw [modelIndexLeft modelLeaf98Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3147 := by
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

end Chunk3462

namespace Chunk3463

def targetRow : Rows := [4080, 4080, 2016, 3584, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 2016, 3584, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3148⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2016, 3584, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 3148⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3148]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3148) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1484) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 652) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 236) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexLeft modelSplit97_100Length (i := 44) (by decide)]
  unfold modelSplit97_100
  rw [modelIndexRight modelLeaf97Length (i := 44) (by decide)]
  unfold modelSplit98_100
  rw [modelIndexLeft modelLeaf98Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3148 := by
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

end Chunk3463

namespace Chunk3464

def targetRow : Rows := [4080, 4080, 2016, 3840, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 2016, 3840, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3149⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2016, 3840, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 3149⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 4080, 2016, 3840, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 3149⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3149]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3149) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1485) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 653) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 237) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexLeft modelSplit97_100Length (i := 45) (by decide)]
  unfold modelSplit97_100
  rw [modelIndexRight modelLeaf97Length (i := 45) (by decide)]
  unfold modelSplit98_100
  rw [modelIndexLeft modelLeaf98Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3149 := by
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

end Chunk3464

namespace Chunk3465

def targetRow : Rows := [4080, 4080, 2016, 3968, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 2016, 3968, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3150⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2016, 3968, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 3150⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 4080, 2016, 3968, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 3150⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 4080, 2016, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 3150⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3150]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3150) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1486) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 654) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 238) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexLeft modelSplit97_100Length (i := 46) (by decide)]
  unfold modelSplit97_100
  rw [modelIndexRight modelLeaf97Length (i := 46) (by decide)]
  unfold modelSplit98_100
  rw [modelIndexLeft modelLeaf98Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3150 := by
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

end Chunk3465

namespace Chunk3466

def targetRow : Rows := [4080, 4080, 2016, 4032, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 2016, 4032, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3151⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2016, 4032, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 3151⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 2016, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 3151⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[4080, 4080, 2016, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩, 3151⟩, #v[0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10, 11]), (⟨[4080, 4080, 2016, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩, 3151⟩, #v[0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3151]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3151) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1487) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 655) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 239) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexLeft modelSplit97_100Length (i := 47) (by decide)]
  unfold modelSplit97_100
  rw [modelIndexRight modelLeaf97Length (i := 47) (by decide)]
  unfold modelSplit98_100
  rw [modelIndexLeft modelLeaf98Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3151 := by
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

end Chunk3466

namespace Chunk3467

def targetRow : Rows := [4080, 4080, 2016, 4064, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 2016, 4064, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3152⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2016, 4064, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 3152⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2016, 4064, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 3152⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 2016, 4064, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 3152⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[4080, 4080, 2016, 4064, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 3152⟩, #v[0, 1, 2, 3, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[4080, 4080, 2016, 4064, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5, 11]⟩, 3152⟩, #v[0, 1, 2, 3, 4, 10, 5, 6, 7, 8, 9, 11]), (⟨[4080, 4080, 4064, 2016, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3152⟩, #v[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4064, 2016, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 3152⟩, #v[0, 1, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 4064, 2016, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 3, 2, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 3152⟩, #v[0, 1, 3, 2, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 4064, 2016, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 3, 2, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 3152⟩, #v[0, 1, 3, 2, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[4080, 4080, 4064, 2016, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 3, 2, 4, 6, 7, 8, 9, 5, 10, 11]⟩, 3152⟩, #v[0, 1, 3, 2, 4, 9, 5, 6, 7, 8, 10, 11]), (⟨[4080, 4080, 4064, 2016, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 3, 2, 4, 6, 7, 8, 9, 10, 5, 11]⟩, 3152⟩, #v[0, 1, 3, 2, 4, 10, 5, 6, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3152]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3152) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1488) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 656) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 240) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexLeft modelSplit97_100Length (i := 48) (by decide)]
  unfold modelSplit97_100
  rw [modelIndexRight modelLeaf97Length (i := 48) (by decide)]
  unfold modelSplit98_100
  rw [modelIndexLeft modelLeaf98Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3152 := by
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

end Chunk3467

namespace Chunk3468

def targetRow : Rows := [4080, 4080, 2288, 1792, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 2288, 1792, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3153⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2288, 1792, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 3153⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2288, 1792, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 3153⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2288, 1792, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 3153⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 2288, 1792, 0, 0, 0, 2048, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 5, 6, 7, 11, 8, 9, 10, 4]⟩, 3153⟩, #v[0, 1, 2, 3, 11, 4, 5, 6, 8, 9, 10, 7]), (⟨[4080, 4080, 2288, 1792, 0, 0, 2048, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 5, 6, 11, 7, 8, 9, 10, 4]⟩, 3153⟩, #v[0, 1, 2, 3, 11, 4, 5, 7, 8, 9, 10, 6]), (⟨[4080, 4080, 2288, 1792, 0, 2048, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 5, 11, 6, 7, 8, 9, 10, 4]⟩, 3153⟩, #v[0, 1, 2, 3, 11, 4, 6, 7, 8, 9, 10, 5]), (⟨[4080, 4080, 2288, 1792, 2048, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4]⟩, 3153⟩, #v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3153]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3153) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1489) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 657) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 241) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexLeft modelSplit97_100Length (i := 49) (by decide)]
  unfold modelSplit97_100
  rw [modelIndexRight modelLeaf97Length (i := 49) (by decide)]
  unfold modelSplit98_100
  rw [modelIndexLeft modelLeaf98Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3153 := by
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

end Chunk3468

namespace Chunk3469

def targetRow : Rows := [4080, 4080, 2544, 1536, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 2544, 1536, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3154⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2544, 1536, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 3154⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2544, 1536, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 3154⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 2544, 1536, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 3154⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 2544, 1536, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]⟩, 3154⟩, #v[0, 1, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]), (⟨[4080, 4080, 2544, 1536, 0, 0, 0, 0, 2048, 0, 0, 0], ⟨#v[0, 1, 2, 3, 5, 6, 7, 8, 11, 9, 10, 4]⟩, 3154⟩, #v[0, 1, 2, 3, 11, 4, 5, 6, 7, 9, 10, 8]), (⟨[4080, 4080, 2544, 1536, 0, 0, 0, 2048, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 5, 6, 7, 11, 8, 9, 10, 4]⟩, 3154⟩, #v[0, 1, 2, 3, 11, 4, 5, 6, 8, 9, 10, 7]), (⟨[4080, 4080, 2544, 1536, 0, 0, 2048, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 5, 6, 11, 7, 8, 9, 10, 4]⟩, 3154⟩, #v[0, 1, 2, 3, 11, 4, 5, 7, 8, 9, 10, 6]), (⟨[4080, 4080, 2544, 1536, 0, 2048, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 5, 11, 6, 7, 8, 9, 10, 4]⟩, 3154⟩, #v[0, 1, 2, 3, 11, 4, 6, 7, 8, 9, 10, 5]), (⟨[4080, 4080, 2544, 1536, 2048, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4]⟩, 3154⟩, #v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3154]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3154) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1490) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 658) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 242) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexLeft modelSplit97_100Length (i := 50) (by decide)]
  unfold modelSplit97_100
  rw [modelIndexRight modelLeaf97Length (i := 50) (by decide)]
  unfold modelSplit98_100
  rw [modelIndexLeft modelLeaf98Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3154 := by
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

end Chunk3469

namespace Chunk3470

def targetRow : Rows := [4080, 4080, 3184, 3968, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 3184, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3155⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 3184, 3968, 0, 0, 0, 0, 0, 0, 2048, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 3155⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3155]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3155) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1491) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 659) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 243) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexLeft modelSplit97_100Length (i := 51) (by decide)]
  unfold modelSplit97_100
  rw [modelIndexRight modelLeaf97Length (i := 51) (by decide)]
  unfold modelSplit98_100
  rw [modelIndexLeft modelLeaf98Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3155 := by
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

end Chunk3470

namespace Chunk3471

def targetRow : Rows := [4080, 4080, 3296, 1792, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 3296, 1792, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3156⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 3296, 1792, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 3156⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 3296, 1792, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 3156⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 3296, 1792, 0, 0, 0, 2048, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 6, 7, 11, 8, 9, 10, 5]⟩, 3156⟩, #v[0, 1, 2, 3, 4, 11, 5, 6, 8, 9, 10, 7]), (⟨[4080, 4080, 3296, 1792, 0, 0, 2048, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 6, 11, 7, 8, 9, 10, 5]⟩, 3156⟩, #v[0, 1, 2, 3, 4, 11, 5, 7, 8, 9, 10, 6]), (⟨[4080, 4080, 3296, 1792, 0, 2048, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 5]⟩, 3156⟩, #v[0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 5])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3156]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3156) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1492) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 660) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 244) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexLeft modelSplit97_100Length (i := 52) (by decide)]
  unfold modelSplit97_100
  rw [modelIndexRight modelLeaf97Length (i := 52) (by decide)]
  unfold modelSplit98_100
  rw [modelIndexLeft modelLeaf98Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3156 := by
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

end Chunk3471

namespace Chunk3472

def targetRow : Rows := [4080, 4080, 3296, 1792, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 3296, 1792, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3157⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3157]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3157) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1493) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 661) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 245) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexLeft modelSplit97_100Length (i := 53) (by decide)]
  unfold modelSplit97_100
  rw [modelIndexRight modelLeaf97Length (i := 53) (by decide)]
  unfold modelSplit98_100
  rw [modelIndexLeft modelLeaf98Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3157 := by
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

end Chunk3472

namespace Chunk3473

def targetRow : Rows := [4080, 4080, 3296, 3840, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 3296, 3840, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3158⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 3296, 3840, 0, 0, 0, 0, 0, 0, 2048, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 3158⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3158]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3158) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1494) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 662) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 246) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexLeft modelSplit97_100Length (i := 54) (by decide)]
  unfold modelSplit97_100
  rw [modelIndexRight modelLeaf97Length (i := 54) (by decide)]
  unfold modelSplit98_100
  rw [modelIndexLeft modelLeaf98Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3158 := by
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

end Chunk3473

namespace Chunk3474

def targetRow : Rows := [4080, 4080, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3159⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 3159⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 3159⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 3159⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 3312, 1792, 0, 0, 0, 2048, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 5, 6, 7, 11, 8, 9, 10, 4]⟩, 3159⟩, #v[0, 1, 2, 3, 11, 4, 5, 6, 8, 9, 10, 7]), (⟨[4080, 4080, 3312, 1792, 0, 0, 2048, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 5, 6, 11, 7, 8, 9, 10, 4]⟩, 3159⟩, #v[0, 1, 2, 3, 11, 4, 5, 7, 8, 9, 10, 6]), (⟨[4080, 4080, 3312, 1792, 0, 2048, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 5, 11, 6, 7, 8, 9, 10, 4]⟩, 3159⟩, #v[0, 1, 2, 3, 11, 4, 6, 7, 8, 9, 10, 5]), (⟨[4080, 4080, 3312, 1792, 2048, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4]⟩, 3159⟩, #v[0, 1, 2, 3, 11, 5, 6, 7, 8, 9, 10, 4])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3159]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3159) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1495) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 663) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 247) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexLeft modelSplit97_100Length (i := 55) (by decide)]
  unfold modelSplit97_100
  rw [modelIndexRight modelLeaf97Length (i := 55) (by decide)]
  unfold modelSplit98_100
  rw [modelIndexLeft modelLeaf98Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3159 := by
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

end Chunk3474

namespace Chunk3475

def targetRow : Rows := [4080, 4080, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 3312, 1792, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3160⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3160]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3160) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1496) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 664) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 248) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexLeft modelSplit97_100Length (i := 56) (by decide)]
  unfold modelSplit97_100
  rw [modelIndexRight modelLeaf97Length (i := 56) (by decide)]
  unfold modelSplit98_100
  rw [modelIndexLeft modelLeaf98Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3160 := by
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

end Chunk3475

namespace Chunk3476

def targetRow : Rows := [4080, 4080, 3312, 3840, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 3312, 3840, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3161⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 3312, 3840, 0, 0, 0, 0, 0, 0, 2048, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 3161⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3161]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3161) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1497) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 665) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 249) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexLeft modelSplit97_100Length (i := 57) (by decide)]
  unfold modelSplit97_100
  rw [modelIndexRight modelLeaf97Length (i := 57) (by decide)]
  unfold modelSplit98_100
  rw [modelIndexLeft modelLeaf98Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3161 := by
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

end Chunk3476

namespace Chunk3477

def targetRow : Rows := [4080, 4080, 3552, 1536, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 3552, 1536, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3162⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 3552, 1536, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 3162⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 3552, 1536, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 3162⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[4080, 4080, 3552, 1536, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩, 3162⟩, #v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]), (⟨[4080, 4080, 3552, 1536, 0, 0, 0, 0, 2048, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 6, 7, 8, 11, 9, 10, 5]⟩, 3162⟩, #v[0, 1, 2, 3, 4, 11, 5, 6, 7, 9, 10, 8]), (⟨[4080, 4080, 3552, 1536, 0, 0, 0, 2048, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 6, 7, 11, 8, 9, 10, 5]⟩, 3162⟩, #v[0, 1, 2, 3, 4, 11, 5, 6, 8, 9, 10, 7]), (⟨[4080, 4080, 3552, 1536, 0, 0, 2048, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 6, 11, 7, 8, 9, 10, 5]⟩, 3162⟩, #v[0, 1, 2, 3, 4, 11, 5, 7, 8, 9, 10, 6]), (⟨[4080, 4080, 3552, 1536, 0, 2048, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 5]⟩, 3162⟩, #v[0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 5])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3162]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3162) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1498) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 666) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 250) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexLeft modelSplit97_100Length (i := 58) (by decide)]
  unfold modelSplit97_100
  rw [modelIndexRight modelLeaf97Length (i := 58) (by decide)]
  unfold modelSplit98_100
  rw [modelIndexLeft modelLeaf98Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3162 := by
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

end Chunk3477

namespace Chunk3478

def targetRow : Rows := [4080, 4080, 3552, 1536, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 3552, 1536, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3163⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3163]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3163) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1499) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 667) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 251) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexLeft modelSplit97_100Length (i := 59) (by decide)]
  unfold modelSplit97_100
  rw [modelIndexRight modelLeaf97Length (i := 59) (by decide)]
  unfold modelSplit98_100
  rw [modelIndexLeft modelLeaf98Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3163 := by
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

end Chunk3478

namespace Chunk3479

def targetRow : Rows := [4080, 4080, 3552, 3584, 0, 0, 0, 0, 0, 0, 0, 1024]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 4080, 3552, 3584, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 3164⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 4080, 3552, 3584, 0, 0, 0, 0, 0, 0, 2048, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 3164⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[3164]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 3164) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1500) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexRight modelSplit78_91Length (i := 668) (by decide)]
  unfold modelSplit91_104
  rw [modelIndexRight modelSplit91_97Length (i := 252) (by decide)]
  unfold modelSplit97_104
  rw [modelIndexLeft modelSplit97_100Length (i := 60) (by decide)]
  unfold modelSplit97_100
  rw [modelIndexRight modelLeaf97Length (i := 60) (by decide)]
  unfold modelSplit98_100
  rw [modelIndexLeft modelLeaf98Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 3164 := by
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

end Chunk3479

#print axioms Chunk3456.target_located
#print axioms Chunk3456.route_verified
#print axioms Chunk3457.target_located
#print axioms Chunk3457.route_verified
#print axioms Chunk3458.target_located
#print axioms Chunk3458.route_verified
#print axioms Chunk3459.target_located
#print axioms Chunk3459.route_verified
#print axioms Chunk3460.target_located
#print axioms Chunk3460.route_verified
#print axioms Chunk3461.target_located
#print axioms Chunk3461.route_verified
#print axioms Chunk3462.target_located
#print axioms Chunk3462.route_verified
#print axioms Chunk3463.target_located
#print axioms Chunk3463.route_verified
#print axioms Chunk3464.target_located
#print axioms Chunk3464.route_verified
#print axioms Chunk3465.target_located
#print axioms Chunk3465.route_verified
#print axioms Chunk3466.target_located
#print axioms Chunk3466.route_verified
#print axioms Chunk3467.target_located
#print axioms Chunk3467.route_verified
#print axioms Chunk3468.target_located
#print axioms Chunk3468.route_verified
#print axioms Chunk3469.target_located
#print axioms Chunk3469.route_verified
#print axioms Chunk3470.target_located
#print axioms Chunk3470.route_verified
#print axioms Chunk3471.target_located
#print axioms Chunk3471.route_verified
#print axioms Chunk3472.target_located
#print axioms Chunk3472.route_verified
#print axioms Chunk3473.target_located
#print axioms Chunk3473.route_verified
#print axioms Chunk3474.target_located
#print axioms Chunk3474.route_verified
#print axioms Chunk3475.target_located
#print axioms Chunk3475.route_verified
#print axioms Chunk3476.target_located
#print axioms Chunk3476.route_verified
#print axioms Chunk3477.target_located
#print axioms Chunk3477.route_verified
#print axioms Chunk3478.target_located
#print axioms Chunk3478.route_verified
#print axioms Chunk3479.target_located
#print axioms Chunk3479.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
