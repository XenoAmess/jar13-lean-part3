module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreSecondRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk3096

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 736]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 736], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2535⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 864], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2535⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 928], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2535⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 960], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2535⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 2535⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 832], ⟨#v[1, 0, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 2535⟩, #v[1, 0, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 896], ⟨#v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 2535⟩, #v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2535]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2535) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1191) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 519) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 199) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 39) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 39) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2535 := by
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

end Chunk3096

namespace Chunk3097

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 744]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 744], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2536⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 752], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2536⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 872], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2536⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 880], ⟨#v[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 11]⟩, 2536⟩, #v[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 936], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2536⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 944], ⟨#v[0, 1, 2, 4, 3, 5, 8, 6, 7, 9, 10, 11]⟩, 2536⟩, #v[0, 1, 2, 4, 3, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 968], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2536⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 976], ⟨#v[0, 1, 2, 4, 3, 8, 5, 6, 7, 9, 10, 11]⟩, 2536⟩, #v[0, 1, 2, 4, 3, 6, 7, 8, 5, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 648], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 2536⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 656], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 2536⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 672], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 2536⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 2536⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 776], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 2536⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 784], ⟨#v[1, 0, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 2536⟩, #v[1, 0, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 800], ⟨#v[1, 0, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 2536⟩, #v[1, 0, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 832], ⟨#v[1, 0, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 2536⟩, #v[1, 0, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2536]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2536) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1192) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 520) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 200) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 40) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 40) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2536 := by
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

end Chunk3097

namespace Chunk3098

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 760]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2537⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2537⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 952], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2537⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 984], ⟨#v[0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩, 2537⟩, #v[0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2537⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 552], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩, 2537⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 560], ⟨#v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩, 2537⟩, #v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 584], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩, 2537⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 592], ⟨#v[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩, 2537⟩, #v[1, 0, 2, 4, 6, 3, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 608], ⟨#v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩, 2537⟩, #v[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 648], ⟨#v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩, 2537⟩, #v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 656], ⟨#v[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩, 2537⟩, #v[1, 0, 2, 4, 7, 3, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 672], ⟨#v[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩, 2537⟩, #v[1, 0, 2, 5, 7, 3, 4, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 704], ⟨#v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩, 2537⟩, #v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2537]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2537) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1193) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 521) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 201) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 41) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 41) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2537 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk3098

namespace Chunk3099

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 992]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 992], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2538⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 896], ⟨#v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 2538⟩, #v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2538]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2538) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1194) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 522) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 202) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 42) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 42) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2538 := by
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

end Chunk3099

namespace Chunk3100

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 1000]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 1000], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2539⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 536, 1008], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2539⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 776], ⟨#v[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 11, 10]⟩, 2539⟩, #v[1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 784], ⟨#v[1, 0, 2, 5, 3, 6, 7, 8, 4, 9, 11, 10]⟩, 2539⟩, #v[1, 0, 2, 4, 8, 3, 5, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 800], ⟨#v[1, 0, 2, 5, 6, 3, 7, 8, 4, 9, 11, 10]⟩, 2539⟩, #v[1, 0, 2, 5, 8, 3, 4, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 832], ⟨#v[1, 0, 2, 5, 6, 7, 3, 8, 4, 9, 11, 10]⟩, 2539⟩, #v[1, 0, 2, 6, 8, 3, 4, 5, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 896], ⟨#v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10]⟩, 2539⟩, #v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2539]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2539) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1195) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 523) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 203) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 43) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 43) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2539 := by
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

end Chunk3100

namespace Chunk3101

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 568]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2540⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2540]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2540) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1196) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 524) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 204) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 44) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 44) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2540 := by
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

end Chunk3101

namespace Chunk3102

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 600]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 600], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2541⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 616], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2541⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 624], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 2541⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 664], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2541⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 680], ⟨#v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩, 2541⟩, #v[0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 688], ⟨#v[0, 1, 2, 5, 3, 4, 7, 6, 8, 9, 10, 11]⟩, 2541⟩, #v[0, 1, 2, 4, 5, 3, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 792], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2541⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 808], ⟨#v[0, 1, 2, 3, 5, 4, 7, 8, 6, 9, 10, 11]⟩, 2541⟩, #v[0, 1, 2, 3, 5, 4, 8, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 816], ⟨#v[0, 1, 2, 5, 3, 4, 7, 8, 6, 9, 10, 11]⟩, 2541⟩, #v[0, 1, 2, 4, 5, 3, 8, 6, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2541]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2541) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1197) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 525) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 205) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 45) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 45) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 13) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2541 := by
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

end Chunk3102

namespace Chunk3103

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 632]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2542⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 696], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2542⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 824], ⟨#v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩, 2542⟩, #v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 568], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2542⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 600], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 2542⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 616], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 2542⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 624], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 2542⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2542]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2542) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1198) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 526) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 206) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 46) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 46) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 14) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2542 := by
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

end Chunk3103

namespace Chunk3104

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 712]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 712], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2543⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 720], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2543⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 736], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 2543⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 840], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2543⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 848], ⟨#v[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 11]⟩, 2543⟩, #v[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 864], ⟨#v[0, 1, 2, 4, 5, 3, 6, 8, 7, 9, 10, 11]⟩, 2543⟩, #v[0, 1, 2, 5, 3, 4, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 904], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2543⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 912], ⟨#v[0, 1, 2, 4, 3, 5, 8, 6, 7, 9, 10, 11]⟩, 2543⟩, #v[0, 1, 2, 4, 3, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 928], ⟨#v[0, 1, 2, 4, 5, 3, 8, 6, 7, 9, 10, 11]⟩, 2543⟩, #v[0, 1, 2, 5, 3, 4, 7, 8, 6, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2543]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2543) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1199) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 527) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 207) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 47) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 47) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 15) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2543 := by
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

end Chunk3104

namespace Chunk3105

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 728]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 728], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2544⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 744], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2544⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 752], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 2544⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 856], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2544⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 872], ⟨#v[0, 1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11]⟩, 2544⟩, #v[0, 1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 880], ⟨#v[0, 1, 2, 5, 3, 4, 6, 8, 7, 9, 10, 11]⟩, 2544⟩, #v[0, 1, 2, 4, 5, 3, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 920], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2544⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 936], ⟨#v[0, 1, 2, 3, 5, 4, 8, 6, 7, 9, 10, 11]⟩, 2544⟩, #v[0, 1, 2, 3, 5, 4, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 944], ⟨#v[0, 1, 2, 5, 3, 4, 8, 6, 7, 9, 10, 11]⟩, 2544⟩, #v[0, 1, 2, 4, 5, 3, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 664], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 2544⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 680], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 2544⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 688], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 2544⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 712], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 2544⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 720], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 2544⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 736], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 2544⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 792], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 2544⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2544]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2544) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1200) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 528) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 208) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 48) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 48) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2544 := by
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

end Chunk3105

namespace Chunk3106

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 728]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 808], ⟨#v[1, 0, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 2544⟩, #v[1, 0, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 816], ⟨#v[1, 0, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 2544⟩, #v[1, 0, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 840], ⟨#v[1, 0, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 2544⟩, #v[1, 0, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 848], ⟨#v[1, 0, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 2544⟩, #v[1, 0, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 864], ⟨#v[1, 0, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 2544⟩, #v[1, 0, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2544]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2544) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1200) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 528) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 208) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 48) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 48) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2544 := by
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

end Chunk3106

namespace Chunk3107

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 760]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2545⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2545⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 952], ⟨#v[0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩, 2545⟩, #v[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 568], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2545⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 600], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]⟩, 2545⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 616], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 11, 10]⟩, 2545⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 624], ⟨#v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]⟩, 2545⟩, #v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 664], ⟨#v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]⟩, 2545⟩, #v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 680], ⟨#v[1, 0, 2, 3, 6, 4, 7, 5, 8, 9, 11, 10]⟩, 2545⟩, #v[1, 0, 2, 3, 5, 7, 4, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 688], ⟨#v[1, 0, 2, 6, 3, 4, 7, 5, 8, 9, 11, 10]⟩, 2545⟩, #v[1, 0, 2, 4, 5, 7, 3, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 712], ⟨#v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]⟩, 2545⟩, #v[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 720], ⟨#v[1, 0, 2, 6, 3, 7, 4, 5, 8, 9, 11, 10]⟩, 2545⟩, #v[1, 0, 2, 4, 6, 7, 3, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 736], ⟨#v[1, 0, 2, 6, 7, 3, 4, 5, 8, 9, 11, 10]⟩, 2545⟩, #v[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2545]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2545) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1201) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 529) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 209) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 49) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 49) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2545 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk3107

namespace Chunk3108

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 960]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 960], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2546⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2546]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2546) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1202) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 530) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 210) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 50) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 50) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2546 := by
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

end Chunk3108

namespace Chunk3109

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 968]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 968], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2547⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 976], ⟨#v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩, 2547⟩, #v[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 992], ⟨#v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩, 2547⟩, #v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 904], ⟨#v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 2547⟩, #v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 912], ⟨#v[1, 0, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 2547⟩, #v[1, 0, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 928], ⟨#v[1, 0, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 2547⟩, #v[1, 0, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 960], ⟨#v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 2547⟩, #v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2547]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2547) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1203) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 531) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 211) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 51) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 51) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2547 := by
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

end Chunk3109

namespace Chunk3110

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 984]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 984], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2548⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 1000], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2548⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 568, 1008], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 2548⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 792], ⟨#v[1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 11, 10]⟩, 2548⟩, #v[1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 808], ⟨#v[1, 0, 2, 3, 6, 4, 7, 8, 5, 9, 11, 10]⟩, 2548⟩, #v[1, 0, 2, 3, 5, 8, 4, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 816], ⟨#v[1, 0, 2, 6, 3, 4, 7, 8, 5, 9, 11, 10]⟩, 2548⟩, #v[1, 0, 2, 4, 5, 8, 3, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 840], ⟨#v[1, 0, 2, 3, 6, 7, 4, 8, 5, 9, 11, 10]⟩, 2548⟩, #v[1, 0, 2, 3, 6, 8, 4, 5, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 848], ⟨#v[1, 0, 2, 6, 3, 7, 4, 8, 5, 9, 11, 10]⟩, 2548⟩, #v[1, 0, 2, 4, 6, 8, 3, 5, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 864], ⟨#v[1, 0, 2, 6, 7, 3, 4, 8, 5, 9, 11, 10]⟩, 2548⟩, #v[1, 0, 2, 5, 6, 8, 3, 4, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 904], ⟨#v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]⟩, 2548⟩, #v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 912], ⟨#v[1, 0, 2, 6, 3, 7, 8, 4, 5, 9, 11, 10]⟩, 2548⟩, #v[1, 0, 2, 4, 7, 8, 3, 5, 6, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 928], ⟨#v[1, 0, 2, 6, 7, 3, 8, 4, 5, 9, 11, 10]⟩, 2548⟩, #v[1, 0, 2, 5, 7, 8, 3, 4, 6, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 960], ⟨#v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10]⟩, 2548⟩, #v[1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2548]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2548) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1204) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 532) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 212) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 52) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 52) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2548 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk3110

namespace Chunk3111

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 632]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2549⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2549]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2549) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1205) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 533) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 213) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 53) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 53) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2549 := by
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

end Chunk3111

namespace Chunk3112

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 696]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 696], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2550⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 728], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2550⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 744], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2550⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 752], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 2550⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2550⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 856], ⟨#v[0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11]⟩, 2550⟩, #v[0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 872], ⟨#v[0, 1, 2, 3, 6, 4, 5, 8, 7, 9, 10, 11]⟩, 2550⟩, #v[0, 1, 2, 3, 5, 6, 4, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 880], ⟨#v[0, 1, 2, 6, 3, 4, 5, 8, 7, 9, 10, 11]⟩, 2550⟩, #v[0, 1, 2, 4, 5, 6, 3, 8, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2550]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2550) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1206) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 534) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 214) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 54) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 54) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2550 := by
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

end Chunk3112

namespace Chunk3113

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 760]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2551⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 2551⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 632], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2551⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 696], ⟨#v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]⟩, 2551⟩, #v[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 728], ⟨#v[1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 11, 10]⟩, 2551⟩, #v[1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 744], ⟨#v[1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 11, 10]⟩, 2551⟩, #v[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 752], ⟨#v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10]⟩, 2551⟩, #v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2551]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2551) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1207) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 535) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 215) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 55) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 55) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2551 := by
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

end Chunk3113

namespace Chunk3114

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 920]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 920], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2552⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 936], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 2552⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 944], ⟨#v[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩, 2552⟩, #v[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 968], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 2552⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 976], ⟨#v[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩, 2552⟩, #v[0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 992], ⟨#v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩, 2552⟩, #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2552]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2552) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1208) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 536) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 216) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 56) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 56) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2552 := by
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

end Chunk3114

namespace Chunk3115

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 952]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 952], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2553⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 984], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 2553⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 1000], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 2553⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 632, 1008], ⟨#v[0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩, 2553⟩, #v[0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 824], ⟨#v[1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 11, 10]⟩, 2553⟩, #v[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 856], ⟨#v[1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 11, 10]⟩, 2553⟩, #v[1, 0, 2, 3, 4, 6, 8, 5, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 872], ⟨#v[1, 0, 2, 3, 7, 4, 5, 8, 6, 9, 11, 10]⟩, 2553⟩, #v[1, 0, 2, 3, 5, 6, 8, 4, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 880], ⟨#v[1, 0, 2, 7, 3, 4, 5, 8, 6, 9, 11, 10]⟩, 2553⟩, #v[1, 0, 2, 4, 5, 6, 8, 3, 7, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 920], ⟨#v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]⟩, 2553⟩, #v[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 936], ⟨#v[1, 0, 2, 3, 7, 4, 8, 5, 6, 9, 11, 10]⟩, 2553⟩, #v[1, 0, 2, 3, 5, 7, 8, 4, 6, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 944], ⟨#v[1, 0, 2, 7, 3, 4, 8, 5, 6, 9, 11, 10]⟩, 2553⟩, #v[1, 0, 2, 4, 5, 7, 8, 3, 6, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 968], ⟨#v[1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 11, 10]⟩, 2553⟩, #v[1, 0, 2, 3, 6, 7, 8, 4, 5, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 976], ⟨#v[1, 0, 2, 7, 3, 8, 4, 5, 6, 9, 11, 10]⟩, 2553⟩, #v[1, 0, 2, 4, 6, 7, 8, 3, 5, 9, 11, 10]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 992], ⟨#v[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 11, 10]⟩, 2553⟩, #v[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2553]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2553) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1209) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 537) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 217) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 57) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 57) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2553 := by
  intro route included
  simp only [rows,pairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Chunk3115

namespace Chunk3116

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 760]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2554⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2554]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2554) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1210) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 538) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 218) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 58) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 58) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2554 := by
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

end Chunk3116

namespace Chunk3117

def targetRow : Rows := [3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 888]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2555⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 952], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 2555⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 984], ⟨#v[0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩, 2555⟩, #v[0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 1000], ⟨#v[0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩, 2555⟩, #v[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), (⟨[3064, 2040, 504, 0, 0, 0, 0, 0, 0, 0, 760, 1008], ⟨#v[0, 1, 2, 7, 3, 4, 5, 6, 8, 9, 10, 11]⟩, 2555⟩, #v[0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2555]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2555) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1211) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 539) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 219) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 59) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 59) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2555 := by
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

end Chunk3117

namespace Chunk3118

def targetRow : Rows := [3064, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2556⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 0, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2556⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩, 2556⟩, #v[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩, 2556⟩, #v[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩, 2556⟩, #v[1, 0, 2, 6, 3, 4, 5, 7, 8, 9, 11, 10]), (⟨[3064, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩, 2556⟩, #v[1, 0, 2, 7, 3, 4, 5, 6, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2556]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2556) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1212) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 540) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 220) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 60) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 60) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2556 := by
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

end Chunk3118

namespace Chunk3119

def targetRow : Rows := [3064, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 8]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[3064, 2040, 1272, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 2557⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[3064, 2040, 2296, 0, 0, 0, 0, 0, 0, 0, 8, 8], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩, 2557⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[2557]? = some targetRow := by
  unfold models
  unfold modelSplit00_84
  rw [modelIndexRight modelSplit00_42Length (i := 2557) (by decide)]
  unfold modelSplit42_84
  rw [modelIndexRight modelSplit42_63Length (i := 1213) (by decide)]
  unfold modelSplit63_84
  rw [modelIndexRight modelSplit63_73Length (i := 541) (by decide)]
  unfold modelSplit73_84
  rw [modelIndexRight modelSplit73_78Length (i := 221) (by decide)]
  unfold modelSplit78_84
  rw [modelIndexLeft modelSplit78_81Length (i := 61) (by decide)]
  unfold modelSplit78_81
  rw [modelIndexRight modelLeaf78Length (i := 61) (by decide)]
  unfold modelSplit79_81
  rw [modelIndexLeft modelLeaf79Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 2557 := by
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

end Chunk3119

#print axioms Chunk3096.target_located
#print axioms Chunk3096.route_verified
#print axioms Chunk3097.target_located
#print axioms Chunk3097.route_verified
#print axioms Chunk3098.target_located
#print axioms Chunk3098.route_verified
#print axioms Chunk3099.target_located
#print axioms Chunk3099.route_verified
#print axioms Chunk3100.target_located
#print axioms Chunk3100.route_verified
#print axioms Chunk3101.target_located
#print axioms Chunk3101.route_verified
#print axioms Chunk3102.target_located
#print axioms Chunk3102.route_verified
#print axioms Chunk3103.target_located
#print axioms Chunk3103.route_verified
#print axioms Chunk3104.target_located
#print axioms Chunk3104.route_verified
#print axioms Chunk3105.target_located
#print axioms Chunk3105.route_verified
#print axioms Chunk3106.target_located
#print axioms Chunk3106.route_verified
#print axioms Chunk3107.target_located
#print axioms Chunk3107.route_verified
#print axioms Chunk3108.target_located
#print axioms Chunk3108.route_verified
#print axioms Chunk3109.target_located
#print axioms Chunk3109.route_verified
#print axioms Chunk3110.target_located
#print axioms Chunk3110.route_verified
#print axioms Chunk3111.target_located
#print axioms Chunk3111.route_verified
#print axioms Chunk3112.target_located
#print axioms Chunk3112.route_verified
#print axioms Chunk3113.target_located
#print axioms Chunk3113.route_verified
#print axioms Chunk3114.target_located
#print axioms Chunk3114.route_verified
#print axioms Chunk3115.target_located
#print axioms Chunk3115.route_verified
#print axioms Chunk3116.target_located
#print axioms Chunk3116.route_verified
#print axioms Chunk3117.target_located
#print axioms Chunk3117.route_verified
#print axioms Chunk3118.target_located
#print axioms Chunk3118.route_verified
#print axioms Chunk3119.target_located
#print axioms Chunk3119.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreSecondRoute
