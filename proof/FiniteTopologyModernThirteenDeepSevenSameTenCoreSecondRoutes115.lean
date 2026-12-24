module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk2760

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 824]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2222⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 856], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2222⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 872], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2222⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 880], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 2222⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 120], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2222⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 184], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 2222⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2222]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2222) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 878) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 206) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 206) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 46) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 46) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2222 := by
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

end Chunk2760

namespace Chunk2761

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 888]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2223⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 120], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2223⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2223]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2223) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 879) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 207) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 207) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 47) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 47) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2223 := by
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

end Chunk2761

namespace Chunk2762

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 896]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 896], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2224⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 240], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 2224⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2224]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2224) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 880) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 208) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 208) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 48) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 48) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2224 := by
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

end Chunk2762

namespace Chunk2763

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 904]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 904], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2225⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 912], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2225⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 928], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 2225⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 960], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 2225⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 232], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 2225⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 240], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 2225⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2225]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2225) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 881) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 209) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 209) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 49) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 49) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2225 := by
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

end Chunk2763

namespace Chunk2764

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 920]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 920], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2226⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 936], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2226⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 944], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 2226⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 968], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2226⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 976], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 2226⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 992], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 2226⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 216], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 2226⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 232], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 2226⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 240], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 2226⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2226]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2226) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 882) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 210) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 210) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 50) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 50) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2226 := by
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

end Chunk2764

namespace Chunk2765

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 952]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 952], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2227⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 984], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2227⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 1000], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2227⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 1008], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 2227⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 184], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 2227⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 216], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 2227⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 232], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 2227⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 240], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 2227⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2227]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2227) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 883) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 211) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 211) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 51) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 51) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2227 := by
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

end Chunk2765

namespace Chunk2766

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2228⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2228]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2228) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 884) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 212) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 212) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 52) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 52) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2228 := by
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

end Chunk2766

namespace Chunk2767

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2229⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2229⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 248], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2229⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2229]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2229) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 885) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 213) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 213) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 53) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 53) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2229 := by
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

end Chunk2767

namespace Chunk2768

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 264]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2230⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 272], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2230⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 288], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 2230⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 320], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 2230⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 384], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 2230⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2230⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 10, 11]⟩, 2230⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 10, 11]⟩, 2230⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 10, 11]⟩, 2230⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 640], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 9, 8, 10, 11]⟩, 2230⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 248], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2230⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2230]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2230) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 886) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 214) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 214) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 54) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 54) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2230 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk2768

namespace Chunk2769

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 280]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2231⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 296], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2231⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 304], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 2231⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 328], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2231⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 336], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 2231⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 352], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 2231⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 392], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2231⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 400], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 2231⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 416], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 2231⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 448], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 2231⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2231⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 2231⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 560], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 10, 11]⟩, 2231⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 2231⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 592], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 9, 8, 10, 11]⟩, 2231⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 608], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 10, 11]⟩, 2231⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2231]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2231) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 887) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 215) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 215) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 55) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 55) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2231 := by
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

end Chunk2769

namespace Chunk2770

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 280]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 648], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 9, 8, 10, 11]⟩, 2231⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 656], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 9, 8, 10, 11]⟩, 2231⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 672], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 9, 8, 10, 11]⟩, 2231⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 704], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 9, 8, 10, 11]⟩, 2231⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 248], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2231⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2231]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2231) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 887) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 215) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 215) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 55) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 55) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2231 := by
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

end Chunk2770

namespace Chunk2771

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 312]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 312], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2232⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 344], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2232⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 360], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2232⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 368], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 2232⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 408], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2232⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 424], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 2232⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 432], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 2232⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 456], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 2232⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 464], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 2232⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 480], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 2232⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2232⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 2232⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]⟩, 2232⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 624], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 10, 11]⟩, 2232⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 664], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 10, 11]⟩, 2232⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 680], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 9, 8, 10, 11]⟩, 2232⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2232]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2232) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 888) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 216) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 216) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 56) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 56) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2232 := by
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

end Chunk2771

namespace Chunk2772

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 312]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 688], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 9, 8, 10, 11]⟩, 2232⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 712], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 9, 8, 10, 11]⟩, 2232⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 720], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 9, 8, 10, 11]⟩, 2232⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 736], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 9, 8, 10, 11]⟩, 2232⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 248], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2232⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2232]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2232) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 888) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 216) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 216) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 56) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 56) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2232 := by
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

end Chunk2772

namespace Chunk2773

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 376]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2233⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 440], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2233⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 472], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2233⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 488], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2233⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 496], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 2233⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2233⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 2233⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 728], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 10, 11]⟩, 2233⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 744], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 9, 8, 10, 11]⟩, 2233⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 752], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 9, 8, 10, 11]⟩, 2233⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 248], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2233⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2233]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2233) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 889) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 217) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 217) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 57) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 57) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2233 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk2773

namespace Chunk2774

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 504]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2234⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2234⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 248], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2234⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2234]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2234) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 890) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 218) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 218) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 58) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 58) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2234 := by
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

end Chunk2774

namespace Chunk2775

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 768]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2235⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 248], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2235⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2235]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2235) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 891) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 219) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 219) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 59) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2235 := by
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

end Chunk2775

namespace Chunk2776

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 776]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 776], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2236⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 784], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2236⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 800], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 2236⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 832], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 2236⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 896], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 2236⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 248], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2236⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2236]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2236) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 892) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 220) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 220) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 60) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 60) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2236 := by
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

end Chunk2776

namespace Chunk2777

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 792]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2237⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 808], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2237⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 816], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 2237⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 840], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2237⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 848], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 2237⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 864], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 2237⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 904], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2237⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 912], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 2237⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 928], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 2237⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 960], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 2237⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 248], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2237⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2237]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2237) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 893) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 221) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 221) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 61) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 61) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2237 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk2777

namespace Chunk2778

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 824]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2238⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 856], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2238⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 872], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2238⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 880], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 2238⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 920], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2238⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 936], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 2238⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 944], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 2238⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 968], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 2238⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 976], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 2238⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 992], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 2238⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 248], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2238⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2238]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2238) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 894) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 222) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 222) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 62) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 62) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2238 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk2778

namespace Chunk2779

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 888]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2239⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 952], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2239⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 984], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2239⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 1000], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2239⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 1008], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 2239⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 248], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2239⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2239]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2239) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 895) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 223) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 223) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 63) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 63) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2239 := by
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

end Chunk2779

namespace Chunk2780

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2240⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2240]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2240) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 896) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 224) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 224) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 64) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexLeft modelLeaf70Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2240 := by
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

end Chunk2780

namespace Chunk2781

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 264]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2241⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 272], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2241⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 288], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 2241⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 320], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 2241⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 384], ⟨#v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩, 2241⟩, #v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 256], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2241⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2241]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2241) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 897) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 225) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 225) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 65) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexLeft modelLeaf70Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2241 := by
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

end Chunk2781

namespace Chunk2782

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 280]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2242⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 296], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2242⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 304], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 2242⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 328], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2242⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 336], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 2242⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 352], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 2242⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 392], ⟨#v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩, 2242⟩, #v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 400], ⟨#v[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩, 2242⟩, #v[0, 1, 2, 4, 7, 3, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 416], ⟨#v[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩, 2242⟩, #v[0, 1, 2, 5, 7, 3, 4, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 448], ⟨#v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩, 2242⟩, #v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 256], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2242⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2242]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2242) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 898) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 226) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 226) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 66) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexLeft modelLeaf70Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2242 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk2782

namespace Chunk2783

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 312]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 312], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2243⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 344], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2243⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 360], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2243⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 368], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 2243⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 408], ⟨#v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩, 2243⟩, #v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 424], ⟨#v[0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩, 2243⟩, #v[0, 1, 2, 3, 5, 7, 4, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 432], ⟨#v[0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩, 2243⟩, #v[0, 1, 2, 4, 5, 7, 3, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 456], ⟨#v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 2243⟩, #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 464], ⟨#v[0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩, 2243⟩, #v[0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 480], ⟨#v[0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩, 2243⟩, #v[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 256], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2243⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2243]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2243) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 899) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 227) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 227) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexRight modelSplit68_70Length (i := 67) (by decide)]
  unfold modelSplit70_73
  rw [modelIndexLeft modelLeaf70Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2243 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk2783

#print axioms Chunk2760.target_located
#print axioms Chunk2760.route_verified
#print axioms Chunk2761.target_located
#print axioms Chunk2761.route_verified
#print axioms Chunk2762.target_located
#print axioms Chunk2762.route_verified
#print axioms Chunk2763.target_located
#print axioms Chunk2763.route_verified
#print axioms Chunk2764.target_located
#print axioms Chunk2764.route_verified
#print axioms Chunk2765.target_located
#print axioms Chunk2765.route_verified
#print axioms Chunk2766.target_located
#print axioms Chunk2766.route_verified
#print axioms Chunk2767.target_located
#print axioms Chunk2767.route_verified
#print axioms Chunk2768.target_located
#print axioms Chunk2768.route_verified
#print axioms Chunk2769.target_located
#print axioms Chunk2769.route_verified
#print axioms Chunk2770.target_located
#print axioms Chunk2770.route_verified
#print axioms Chunk2771.target_located
#print axioms Chunk2771.route_verified
#print axioms Chunk2772.target_located
#print axioms Chunk2772.route_verified
#print axioms Chunk2773.target_located
#print axioms Chunk2773.route_verified
#print axioms Chunk2774.target_located
#print axioms Chunk2774.route_verified
#print axioms Chunk2775.target_located
#print axioms Chunk2775.route_verified
#print axioms Chunk2776.target_located
#print axioms Chunk2776.route_verified
#print axioms Chunk2777.target_located
#print axioms Chunk2777.route_verified
#print axioms Chunk2778.target_located
#print axioms Chunk2778.route_verified
#print axioms Chunk2779.target_located
#print axioms Chunk2779.route_verified
#print axioms Chunk2780.target_located
#print axioms Chunk2780.route_verified
#print axioms Chunk2781.target_located
#print axioms Chunk2781.route_verified
#print axioms Chunk2782.target_located
#print axioms Chunk2782.route_verified
#print axioms Chunk2783.target_located
#print axioms Chunk2783.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
