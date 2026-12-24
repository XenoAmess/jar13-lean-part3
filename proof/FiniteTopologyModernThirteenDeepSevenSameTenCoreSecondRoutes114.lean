module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk2736

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 824]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2198⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 56], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2198⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2198]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2198) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 854) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 182) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 182) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 22) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexLeft modelLeaf68Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2198 := by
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

end Chunk2736

namespace Chunk2737

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 832]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 832], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2199⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 896], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2199⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 112], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 2199⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 176], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 2199⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 208], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 2199⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 224], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 2199⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2199]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2199) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 855) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 183) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 183) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 23) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexLeft modelLeaf68Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2199 := by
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

end Chunk2737

namespace Chunk2738

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 840]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 840], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2200⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 848], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2200⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 864], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 2200⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 904], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2200⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 912], ⟨#v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]⟩, 2200⟩, #v[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 928], ⟨#v[0, 1, 2, 4, 5, 3, 7, 6, 8, 9, 10, 11]⟩, 2200⟩, #v[0, 1, 2, 5, 3, 4, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 104], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 2200⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 112], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 2200⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 168], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 2200⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 176], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 2200⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 200], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 2200⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 208], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 2200⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2200]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2200) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 856) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 184) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 184) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 24) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexLeft modelLeaf68Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2200 := by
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

end Chunk2738

namespace Chunk2739

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 856]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 856], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2201⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 872], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2201⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 880], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 2201⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 920], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2201⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 936], ⟨#v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 2201⟩, #v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 944], ⟨#v[0, 1, 2, 5, 3, 4, 7, 6, 8, 9, 10, 11]⟩, 2201⟩, #v[0, 1, 2, 4, 5, 3, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 88], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 2201⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 104], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 2201⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 112], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 2201⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 152], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 2201⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 168], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 2201⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 176], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 2201⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2201]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2201) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 857) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 185) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 185) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 25) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexLeft modelLeaf68Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2201 := by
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

end Chunk2739

namespace Chunk2740

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 888]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2202⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 952], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2202⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 56], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2202⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 88], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 2202⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 104], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 2202⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 112], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 2202⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2202]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2202) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 858) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 186) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 186) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 26) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexLeft modelLeaf68Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2202 := by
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

end Chunk2740

namespace Chunk2741

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 960]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 960], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2203⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 224], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 2203⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2203]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2203) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 859) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 187) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 187) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 27) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexLeft modelLeaf68Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2203 := by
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

end Chunk2741

namespace Chunk2742

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 968]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 968], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2204⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 976], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2204⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 992], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 2204⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 200], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 2204⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 208], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 2204⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 824, 224], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 2204⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2204]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2204) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 860) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 188) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 188) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 28) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexLeft modelLeaf68Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2204 := by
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

end Chunk2742

namespace Chunk2743

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 984]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 984], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2205⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1000], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2205⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 56, 1008], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 2205⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 152], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 2205⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 168], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 2205⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 176], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 2205⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 200], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 2205⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 208], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 2205⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 888, 224], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 2205⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2205]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2205) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 861) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 189) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 189) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 29) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexLeft modelLeaf68Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2205 := by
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

end Chunk2743

namespace Chunk2744

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 120]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2206⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2206]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2206) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 862) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 190) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 190) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 30) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexLeft modelLeaf68Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2206 := by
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

end Chunk2744

namespace Chunk2745

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 184]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 184], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2207⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 216], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2207⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 232], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2207⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 240], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 2207⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2207]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2207) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 863) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 191) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 191) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 31) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexLeft modelLeaf68Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2207 := by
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

end Chunk2745

namespace Chunk2746

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 248]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2208⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 120], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2208⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 184], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 2208⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 216], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 2208⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 232], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 2208⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 248, 240], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 2208⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2208]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2208) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 864) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 192) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 192) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 32) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 32) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2208 := by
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

end Chunk2746

namespace Chunk2747

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2209⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2209⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 120], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2209⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 184], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 2209⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 216], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 2209⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 232], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 2209⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 256, 240], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 2209⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2209]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2209) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 865) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 193) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 193) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 33) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 33) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2209 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk2747

namespace Chunk2748

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 264]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2210⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 272], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2210⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 288], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 2210⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 320], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 2210⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2210⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 528], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 10, 11]⟩, 2210⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 544], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 10, 11]⟩, 2210⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 576], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 10, 11]⟩, 2210⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 120], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2210⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 184], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 2210⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 216], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 2210⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 232], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 2210⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2210]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2210) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 866) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 194) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 194) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 34) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 34) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2210 := by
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

end Chunk2748

namespace Chunk2749

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 280]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2211⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 296], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2211⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 304], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 2211⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 328], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2211⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 336], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 2211⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 352], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 2211⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2211⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 552], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 2211⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 560], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 10, 11]⟩, 2211⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 584], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 2211⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 592], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 9, 8, 10, 11]⟩, 2211⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 608], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 10, 11]⟩, 2211⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 120], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2211⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 184], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 2211⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 216], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 2211⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2211]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2211) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 867) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 195) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 195) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 35) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 35) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2211 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk2749

namespace Chunk2750

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 312]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 312], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2212⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 344], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2212⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 360], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2212⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 368], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 2212⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2212⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 600], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 2212⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 616], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]⟩, 2212⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 624], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 10, 11]⟩, 2212⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 120], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2212⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 184], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 2212⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2212]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2212) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 868) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 196) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 196) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 36) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 36) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2212 := by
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

end Chunk2750

namespace Chunk2751

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 376]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2213⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2213⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 120], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2213⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2213]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2213) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 869) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 197) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 197) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 37) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 37) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2213 := by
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

end Chunk2751

namespace Chunk2752

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 384]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 384], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2214⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 640], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2214⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 264, 240], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 2214⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2214]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2214) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 870) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 198) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 198) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 38) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 38) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2214 := by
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

end Chunk2752

namespace Chunk2753

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 392]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 392], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2215⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 400], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2215⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 416], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 2215⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 448], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 2215⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 648], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2215⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 656], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 10, 11]⟩, 2215⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 672], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 10, 11]⟩, 2215⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 704], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 10, 11]⟩, 2215⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 232], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 2215⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 280, 240], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 2215⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2215]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2215) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 871) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 199) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 199) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 39) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 39) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2215 := by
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

end Chunk2753

namespace Chunk2754

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 408]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 408], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2216⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 424], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2216⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 432], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 2216⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 456], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2216⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 464], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 2216⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 480], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 2216⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 664], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2216⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 680], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 2216⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 688], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 10, 11]⟩, 2216⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 712], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 2216⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 720], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 9, 8, 10, 11]⟩, 2216⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 736], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 10, 11]⟩, 2216⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 216], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 2216⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 232], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 2216⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 312, 240], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 2216⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2216]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2216) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 872) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 200) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 200) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 40) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 40) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2216 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk2754

namespace Chunk2755

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 440]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 440], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2217⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 472], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2217⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 488], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2217⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 496], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 2217⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 696], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2217⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 728], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 2217⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 744], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]⟩, 2217⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 752], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 9, 8, 10, 11]⟩, 2217⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 184], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 2217⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 216], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 2217⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 232], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 2217⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 376, 240], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 2217⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2217]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2217) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 873) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 201) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 201) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 41) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 41) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2217 := by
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

end Chunk2755

namespace Chunk2756

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 504]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2218⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 2218⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 120], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2218⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 184], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 2218⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 216], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 2218⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 232], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 2218⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 504, 240], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 2218⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2218]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2218) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 874) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 202) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 202) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 42) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 42) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2218 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk2756

namespace Chunk2757

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 768]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2219⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 120], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2219⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 184], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 2219⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 216], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 2219⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 232], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 2219⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 768, 240], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 2219⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2219]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2219) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 875) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 203) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 203) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 43) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 43) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2219 := by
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

end Chunk2757

namespace Chunk2758

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 776]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 776], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2220⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 784], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2220⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 800], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 2220⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 832], ⟨#v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩, 2220⟩, #v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 120], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2220⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 184], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 2220⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 216], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 2220⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 776, 232], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 2220⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2220]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2220) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 876) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 204) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 204) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 44) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 44) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2220 := by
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

end Chunk2758

namespace Chunk2759

def targetRow : Rows := [3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 792]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2221⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 808], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2221⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 816], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 2221⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 840], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2221⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 848], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 2221⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 120, 864], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 2221⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 120], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2221⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 184], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 2221⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 248, 0, 0, 0, 0, 0, 0, 0, 792, 216], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 2221⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2221]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2221) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 877) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexLeft modelSplit63_73Length (i := 205) (by decide)]
  unfold modelSplit63_73
  rw [modelIndexRight modelSplit63_68Length (i := 205) (by decide)]
  unfold modelSplit68_73
  rw [modelIndexLeft modelSplit68_70Length (i := 45) (by decide)]
  unfold modelSplit68_70
  rw [modelIndexRight modelLeaf68Length (i := 45) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2221 := by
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

end Chunk2759

#print axioms Chunk2736.target_located
#print axioms Chunk2736.route_verified
#print axioms Chunk2737.target_located
#print axioms Chunk2737.route_verified
#print axioms Chunk2738.target_located
#print axioms Chunk2738.route_verified
#print axioms Chunk2739.target_located
#print axioms Chunk2739.route_verified
#print axioms Chunk2740.target_located
#print axioms Chunk2740.route_verified
#print axioms Chunk2741.target_located
#print axioms Chunk2741.route_verified
#print axioms Chunk2742.target_located
#print axioms Chunk2742.route_verified
#print axioms Chunk2743.target_located
#print axioms Chunk2743.route_verified
#print axioms Chunk2744.target_located
#print axioms Chunk2744.route_verified
#print axioms Chunk2745.target_located
#print axioms Chunk2745.route_verified
#print axioms Chunk2746.target_located
#print axioms Chunk2746.route_verified
#print axioms Chunk2747.target_located
#print axioms Chunk2747.route_verified
#print axioms Chunk2748.target_located
#print axioms Chunk2748.route_verified
#print axioms Chunk2749.target_located
#print axioms Chunk2749.route_verified
#print axioms Chunk2750.target_located
#print axioms Chunk2750.route_verified
#print axioms Chunk2751.target_located
#print axioms Chunk2751.route_verified
#print axioms Chunk2752.target_located
#print axioms Chunk2752.route_verified
#print axioms Chunk2753.target_located
#print axioms Chunk2753.route_verified
#print axioms Chunk2754.target_located
#print axioms Chunk2754.route_verified
#print axioms Chunk2755.target_located
#print axioms Chunk2755.route_verified
#print axioms Chunk2756.target_located
#print axioms Chunk2756.route_verified
#print axioms Chunk2757.target_located
#print axioms Chunk2757.route_verified
#print axioms Chunk2758.target_located
#print axioms Chunk2758.route_verified
#print axioms Chunk2759.target_located
#print axioms Chunk2759.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
