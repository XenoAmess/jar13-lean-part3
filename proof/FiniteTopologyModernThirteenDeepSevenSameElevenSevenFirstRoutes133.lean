module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk3192

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2879⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2879⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2879⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2879]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2879) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1215) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 383) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 383) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 191) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 95) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexLeft modelLeaf89Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2879 := by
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

end Chunk3192

namespace Chunk3193

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 48]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2880⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2880⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2880⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2880]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2880) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1216) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 384) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 384) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 192) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 96) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 32) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2880 := by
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

end Chunk3193

namespace Chunk3194

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 112]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 112], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2881⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2881]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2881) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1217) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 385) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 385) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 193) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 97) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 33) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2881 := by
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

end Chunk3194

namespace Chunk3195

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2882⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2882⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2882]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2882) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1218) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 386) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 386) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 194) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 98) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 34) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2882 := by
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

end Chunk3195

namespace Chunk3196

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 144]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2883⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2883⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2883⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2883⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 2, 1, 3, 5, 4, 6, 8, 7, 9, 10, 11]⟩, 2883⟩, #v[0, 2, 1, 3, 5, 4, 6, 8, 7, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 2, 1, 3, 5, 6, 4, 8, 7, 9, 10, 11]⟩, 2883⟩, #v[0, 2, 1, 3, 6, 4, 5, 8, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2883]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2883) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1219) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 387) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 387) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 195) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 99) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 35) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2883 := by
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

end Chunk3196

namespace Chunk3197

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 176]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2884⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2884⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2884⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2884⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[0, 2, 1, 3, 4, 6, 5, 8, 7, 9, 10, 11]⟩, 2884⟩, #v[0, 2, 1, 3, 4, 6, 5, 8, 7, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 2, 1, 3, 6, 4, 5, 8, 7, 9, 10, 11]⟩, 2884⟩, #v[0, 2, 1, 3, 5, 6, 4, 8, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2884]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2884) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1220) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 388) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 388) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 196) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 100) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 36) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2884 := by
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

end Chunk3197

namespace Chunk3198

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2885⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2885⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2885]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2885) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1221) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 389) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 389) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 197) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 101) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 37) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2885 := by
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

end Chunk3198

namespace Chunk3199

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 384]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2886⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2886]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2886) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1222) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 390) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 390) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 198) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 102) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 38) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2886 := by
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

end Chunk3199

namespace Chunk3200

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 400]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2887⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2887⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2887⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2887]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2887) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1223) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 391) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 391) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 199) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 103) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 39) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2887 := by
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

end Chunk3200

namespace Chunk3201

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 432]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2888⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2888⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2888⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2888]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2888) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1224) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 392) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 392) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 200) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 104) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 40) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2888 := by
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

end Chunk3201

namespace Chunk3202

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 496]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2889⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2889]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2889) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1225) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 393) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 393) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 201) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 105) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 41) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2889 := by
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

end Chunk3202

namespace Chunk3203

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 512]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2890⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2890⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2890]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2890) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1226) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 394) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 394) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 202) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 106) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 42) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2890 := by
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

end Chunk3203

namespace Chunk3204

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 528]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2891⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2891⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2891⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2891⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 2891⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 10, 9, 11]⟩, 2891⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2891]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2891) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1227) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 395) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 395) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 203) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 107) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 43) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2891 := by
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

end Chunk3204

namespace Chunk3205

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 560]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2892⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2892⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2892⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2892⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 2892⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]⟩, 2892⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2892]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2892) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1228) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 396) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 396) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 204) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 108) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 44) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2892 := by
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

end Chunk3205

namespace Chunk3206

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 624]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2893⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2893⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2893]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2893) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1229) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 397) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 397) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 205) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 109) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 45) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2893 := by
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

end Chunk3206

namespace Chunk3207

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 640]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2894⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2894⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2894⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 10, 9, 11]⟩, 2894⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2894]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2894) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1230) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 398) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 398) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 206) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 110) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 46) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2894 := by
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

end Chunk3207

namespace Chunk3208

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 656]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2895⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2895⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2895⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2895⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 2, 1, 3, 5, 4, 6, 8, 7, 9, 10, 11]⟩, 2895⟩, #v[0, 2, 1, 3, 5, 4, 6, 8, 7, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 2, 1, 3, 5, 6, 4, 8, 7, 9, 10, 11]⟩, 2895⟩, #v[0, 2, 1, 3, 6, 4, 5, 8, 7, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2895⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 2895⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 10, 9, 11]⟩, 2895⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 10, 9, 11]⟩, 2895⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 10, 9, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 2, 1, 3, 5, 4, 6, 8, 7, 10, 9, 11]⟩, 2895⟩, #v[0, 2, 1, 3, 5, 4, 6, 8, 7, 10, 9, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 2, 1, 3, 5, 6, 4, 8, 7, 10, 9, 11]⟩, 2895⟩, #v[0, 2, 1, 3, 6, 4, 5, 8, 7, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2895]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2895) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1231) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 399) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 399) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 207) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 111) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 47) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2895 := by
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

end Chunk3208

namespace Chunk3209

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 688]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2896⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2896⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2896⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2896⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[0, 2, 1, 3, 4, 6, 5, 8, 7, 9, 10, 11]⟩, 2896⟩, #v[0, 2, 1, 3, 4, 6, 5, 8, 7, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 2, 1, 3, 6, 4, 5, 8, 7, 9, 10, 11]⟩, 2896⟩, #v[0, 2, 1, 3, 5, 6, 4, 8, 7, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2896⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 2896⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]⟩, 2896⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 10, 9, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 10, 9, 11]⟩, 2896⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 10, 9, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[0, 2, 1, 3, 4, 6, 5, 8, 7, 10, 9, 11]⟩, 2896⟩, #v[0, 2, 1, 3, 4, 6, 5, 8, 7, 10, 9, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 2, 1, 3, 6, 4, 5, 8, 7, 10, 9, 11]⟩, 2896⟩, #v[0, 2, 1, 3, 5, 6, 4, 8, 7, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2896]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2896) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1232) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 400) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 400) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 208) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 112) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 48) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2896 := by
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

end Chunk3209

namespace Chunk3210

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 752]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2897⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2897⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2897⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[0, 2, 1, 3, 4, 5, 6, 8, 7, 10, 9, 11]⟩, 2897⟩, #v[0, 2, 1, 3, 4, 5, 6, 8, 7, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2897]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2897) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1233) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 401) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 401) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 209) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 113) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 49) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2897 := by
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

end Chunk3210

namespace Chunk3211

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 896]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2898⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2898⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2898]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2898) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1234) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 402) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 402) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 210) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 114) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 50) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2898 := by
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

end Chunk3211

namespace Chunk3212

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 912]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2899⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2899⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2899⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2899⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 2899⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 10, 9, 11]⟩, 2899⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2899]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2899) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1235) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 403) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 403) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 211) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 115) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 51) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2899 := by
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

end Chunk3212

namespace Chunk3213

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 944]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2900⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2900⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2900⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2900⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 2900⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]⟩, 2900⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2900]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2900) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1236) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 404) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 404) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 212) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 116) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 52) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2900 := by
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

end Chunk3213

namespace Chunk3214

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1008]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1008], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2901⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 2901⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2901]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2901) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1237) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 405) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 405) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 213) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 117) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 53) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2901 := by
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

end Chunk3214

namespace Chunk3215

def targetRow : Rows := [4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1536]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2902⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2902]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 2902) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexRight modelSplit52_78Length (i := 1238) (by decide)]
  unfold modelSplit78_104
  rw [modelIndexLeft modelSplit78_91Length (i := 406) (by decide)]
  unfold modelSplit78_91
  rw [modelIndexRight modelSplit78_84Length (i := 406) (by decide)]
  unfold modelSplit84_91
  rw [modelIndexRight modelSplit84_87Length (i := 214) (by decide)]
  unfold modelSplit87_91
  rw [modelIndexRight modelSplit87_89Length (i := 118) (by decide)]
  unfold modelSplit89_91
  rw [modelIndexRight modelLeaf89Length (i := 54) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2902 := by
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

end Chunk3215

#print axioms Chunk3192.target_located
#print axioms Chunk3192.route_verified
#print axioms Chunk3193.target_located
#print axioms Chunk3193.route_verified
#print axioms Chunk3194.target_located
#print axioms Chunk3194.route_verified
#print axioms Chunk3195.target_located
#print axioms Chunk3195.route_verified
#print axioms Chunk3196.target_located
#print axioms Chunk3196.route_verified
#print axioms Chunk3197.target_located
#print axioms Chunk3197.route_verified
#print axioms Chunk3198.target_located
#print axioms Chunk3198.route_verified
#print axioms Chunk3199.target_located
#print axioms Chunk3199.route_verified
#print axioms Chunk3200.target_located
#print axioms Chunk3200.route_verified
#print axioms Chunk3201.target_located
#print axioms Chunk3201.route_verified
#print axioms Chunk3202.target_located
#print axioms Chunk3202.route_verified
#print axioms Chunk3203.target_located
#print axioms Chunk3203.route_verified
#print axioms Chunk3204.target_located
#print axioms Chunk3204.route_verified
#print axioms Chunk3205.target_located
#print axioms Chunk3205.route_verified
#print axioms Chunk3206.target_located
#print axioms Chunk3206.route_verified
#print axioms Chunk3207.target_located
#print axioms Chunk3207.route_verified
#print axioms Chunk3208.target_located
#print axioms Chunk3208.route_verified
#print axioms Chunk3209.target_located
#print axioms Chunk3209.route_verified
#print axioms Chunk3210.target_located
#print axioms Chunk3210.route_verified
#print axioms Chunk3211.target_located
#print axioms Chunk3211.route_verified
#print axioms Chunk3212.target_located
#print axioms Chunk3212.route_verified
#print axioms Chunk3213.target_located
#print axioms Chunk3213.route_verified
#print axioms Chunk3214.target_located
#print axioms Chunk3214.route_verified
#print axioms Chunk3215.target_located
#print axioms Chunk3215.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
