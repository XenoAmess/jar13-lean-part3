module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk2160

def targetRow : Rows := [2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 144]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11]⟩, 1948⟩, #v[1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[1, 0, 2, 3, 5, 6, 4, 8, 7, 9, 10, 11]⟩, 1948⟩, #v[1, 0, 2, 3, 6, 4, 5, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1948⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[1, 0, 2, 3, 5, 4, 6, 8, 9, 7, 10, 11]⟩, 1948⟩, #v[1, 0, 2, 3, 5, 4, 6, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[1, 0, 2, 3, 5, 6, 4, 8, 9, 7, 10, 11]⟩, 1948⟩, #v[1, 0, 2, 3, 6, 4, 5, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1948⟩, #v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[1, 0, 2, 3, 5, 4, 6, 8, 9, 10, 7, 11]⟩, 1948⟩, #v[1, 0, 2, 3, 5, 4, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[1, 0, 2, 3, 5, 6, 4, 8, 9, 10, 7, 11]⟩, 1948⟩, #v[1, 0, 2, 3, 6, 4, 5, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1948]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1948) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 284) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 284) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 284) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 92) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 92) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexRight modelLeaf59Length (i := 60) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1948 := by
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

end Chunk2160

namespace Chunk2161

def targetRow : Rows := [2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 176]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1949⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1949⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1949⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1949⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11]⟩, 1949⟩, #v[0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 1, 2, 3, 6, 4, 5, 8, 7, 9, 10, 11]⟩, 1949⟩, #v[0, 1, 2, 3, 5, 6, 4, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1949⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[0, 1, 2, 3, 4, 6, 5, 8, 9, 7, 10, 11]⟩, 1949⟩, #v[0, 1, 2, 3, 4, 6, 5, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[0, 1, 2, 3, 6, 4, 5, 8, 9, 7, 10, 11]⟩, 1949⟩, #v[0, 1, 2, 3, 5, 6, 4, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1949⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[0, 1, 2, 3, 4, 6, 5, 8, 9, 10, 7, 11]⟩, 1949⟩, #v[0, 1, 2, 3, 4, 6, 5, 10, 7, 8, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[0, 1, 2, 3, 6, 4, 5, 8, 9, 10, 7, 11]⟩, 1949⟩, #v[0, 1, 2, 3, 5, 6, 4, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1949⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1949⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1949⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1949⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1949]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1949) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 285) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 285) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 285) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 93) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 93) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexRight modelLeaf59Length (i := 61) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1949 := by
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

end Chunk2161

namespace Chunk2162

def targetRow : Rows := [2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 176]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[1, 0, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11]⟩, 1949⟩, #v[1, 0, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[1, 0, 2, 3, 6, 4, 5, 8, 7, 9, 10, 11]⟩, 1949⟩, #v[1, 0, 2, 3, 5, 6, 4, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1949⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[1, 0, 2, 3, 4, 6, 5, 8, 9, 7, 10, 11]⟩, 1949⟩, #v[1, 0, 2, 3, 4, 6, 5, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[1, 0, 2, 3, 6, 4, 5, 8, 9, 7, 10, 11]⟩, 1949⟩, #v[1, 0, 2, 3, 5, 6, 4, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1949⟩, #v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[1, 0, 2, 3, 4, 6, 5, 8, 9, 10, 7, 11]⟩, 1949⟩, #v[1, 0, 2, 3, 4, 6, 5, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[1, 0, 2, 3, 6, 4, 5, 8, 9, 10, 7, 11]⟩, 1949⟩, #v[1, 0, 2, 3, 5, 6, 4, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1949]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1949) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 285) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 285) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 285) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 93) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 93) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexRight modelLeaf59Length (i := 61) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1949 := by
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

end Chunk2162

namespace Chunk2163

def targetRow : Rows := [2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 240]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1950⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1950⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1950⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1950⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 240], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1950⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 368], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1950⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 624], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1950⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1136], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1950⟩, #v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1950]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1950) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 286) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 286) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 286) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 94) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 94) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexRight modelLeaf59Length (i := 62) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1950 := by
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

end Chunk2163

namespace Chunk2164

def targetRow : Rows := [2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 384]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1951⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1951⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1951⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1951⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1951⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1951⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1951⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1951⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1951⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1951⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1951⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1951⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1951]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1951) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 287) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 287) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 287) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexLeft modelSplit58_61Length (i := 95) (by decide)]
  unfold modelSplit58_61
  rw [modelIndexRight modelLeaf58Length (i := 95) (by decide)]
  unfold modelSplit59_61
  rw [modelIndexRight modelLeaf59Length (i := 63) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1951 := by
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

end Chunk2164

namespace Chunk2165

def targetRow : Rows := [2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 400]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1952⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1952⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1952⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1952⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 1952⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 1952⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1952⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 1, 2, 3, 5, 4, 6, 9, 7, 8, 10, 11]⟩, 1952⟩, #v[0, 1, 2, 3, 5, 4, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 1, 2, 3, 5, 6, 4, 9, 7, 8, 10, 11]⟩, 1952⟩, #v[0, 1, 2, 3, 6, 4, 5, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1952⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 1952⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 9, 10, 8, 11]⟩, 1952⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1952⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 1, 2, 3, 5, 4, 6, 9, 7, 10, 8, 11]⟩, 1952⟩, #v[0, 1, 2, 3, 5, 4, 6, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 1, 2, 3, 5, 6, 4, 9, 7, 10, 8, 11]⟩, 1952⟩, #v[0, 1, 2, 3, 6, 4, 5, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1952⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1952]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1952) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 288) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 288) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 288) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 96) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 0) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1952 := by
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

end Chunk2165

namespace Chunk2166

def targetRow : Rows := [2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 400]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 2, 3, 5, 4, 6, 9, 10, 7, 8, 11]⟩, 1952⟩, #v[0, 1, 2, 3, 5, 4, 6, 9, 10, 7, 8, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 2, 3, 5, 6, 4, 9, 10, 7, 8, 11]⟩, 1952⟩, #v[0, 1, 2, 3, 6, 4, 5, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1952⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1952⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1952⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1952⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 1952⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 1952⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1952⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[1, 0, 2, 3, 5, 4, 6, 9, 7, 8, 10, 11]⟩, 1952⟩, #v[1, 0, 2, 3, 5, 4, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[1, 0, 2, 3, 5, 6, 4, 9, 7, 8, 10, 11]⟩, 1952⟩, #v[1, 0, 2, 3, 6, 4, 5, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1952⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 1952⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 9, 10, 8, 11]⟩, 1952⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1952⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[1, 0, 2, 3, 5, 4, 6, 9, 7, 10, 8, 11]⟩, 1952⟩, #v[1, 0, 2, 3, 5, 4, 6, 8, 10, 7, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1952]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1952) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 288) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 288) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 288) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 96) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 0) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1952 := by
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

end Chunk2166

namespace Chunk2167

def targetRow : Rows := [2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 400]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[1, 0, 2, 3, 5, 6, 4, 9, 7, 10, 8, 11]⟩, 1952⟩, #v[1, 0, 2, 3, 6, 4, 5, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1952⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[1, 0, 2, 3, 5, 4, 6, 9, 10, 7, 8, 11]⟩, 1952⟩, #v[1, 0, 2, 3, 5, 4, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[1, 0, 2, 3, 5, 6, 4, 9, 10, 7, 8, 11]⟩, 1952⟩, #v[1, 0, 2, 3, 6, 4, 5, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1952]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1952) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 288) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 288) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 288) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 96) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 0) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1952 := by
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

end Chunk2167

namespace Chunk2168

def targetRow : Rows := [2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 432]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1953⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1953⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1953⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1953⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 1953⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]⟩, 1953⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1953⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[0, 1, 2, 3, 4, 6, 5, 9, 7, 8, 10, 11]⟩, 1953⟩, #v[0, 1, 2, 3, 4, 6, 5, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 1, 2, 3, 6, 4, 5, 9, 7, 8, 10, 11]⟩, 1953⟩, #v[0, 1, 2, 3, 5, 6, 4, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1953⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8, 11]⟩, 1953⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 9, 10, 8, 11]⟩, 1953⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1953⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[0, 1, 2, 3, 4, 6, 5, 9, 7, 10, 8, 11]⟩, 1953⟩, #v[0, 1, 2, 3, 4, 6, 5, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 1, 2, 3, 6, 4, 5, 9, 7, 10, 8, 11]⟩, 1953⟩, #v[0, 1, 2, 3, 5, 6, 4, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1953⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1953]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1953) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 289) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 289) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 289) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 97) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 1) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1953 := by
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

end Chunk2168

namespace Chunk2169

def targetRow : Rows := [2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 432]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[0, 1, 2, 3, 4, 6, 5, 9, 10, 7, 8, 11]⟩, 1953⟩, #v[0, 1, 2, 3, 4, 6, 5, 9, 10, 7, 8, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 1, 2, 3, 6, 4, 5, 9, 10, 7, 8, 11]⟩, 1953⟩, #v[0, 1, 2, 3, 5, 6, 4, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1953⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1953⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1953⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1953⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 1953⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]⟩, 1953⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1953⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[1, 0, 2, 3, 4, 6, 5, 9, 7, 8, 10, 11]⟩, 1953⟩, #v[1, 0, 2, 3, 4, 6, 5, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[1, 0, 2, 3, 6, 4, 5, 9, 7, 8, 10, 11]⟩, 1953⟩, #v[1, 0, 2, 3, 5, 6, 4, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1953⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 9, 10, 8, 11]⟩, 1953⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 9, 10, 8, 11]⟩, 1953⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1953⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[1, 0, 2, 3, 4, 6, 5, 9, 7, 10, 8, 11]⟩, 1953⟩, #v[1, 0, 2, 3, 4, 6, 5, 8, 10, 7, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1953]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1953) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 289) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 289) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 289) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 97) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 1) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1953 := by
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

end Chunk2169

namespace Chunk2170

def targetRow : Rows := [2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 432]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[1, 0, 2, 3, 6, 4, 5, 9, 7, 10, 8, 11]⟩, 1953⟩, #v[1, 0, 2, 3, 5, 6, 4, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1953⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[1, 0, 2, 3, 4, 6, 5, 9, 10, 7, 8, 11]⟩, 1953⟩, #v[1, 0, 2, 3, 4, 6, 5, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[1, 0, 2, 3, 6, 4, 5, 9, 10, 7, 8, 11]⟩, 1953⟩, #v[1, 0, 2, 3, 5, 6, 4, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1953]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1953) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 289) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 289) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 289) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 97) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 1) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1953 := by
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

end Chunk2170

namespace Chunk2171

def targetRow : Rows := [2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 496]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1954⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1954⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1954⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1954⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1954⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1954⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 496], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1954⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 752], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1954⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 880], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 1954⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1264], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1954⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1392], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 1954⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1648], ⟨#v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 1954⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1954]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1954) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 290) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 290) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 290) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 98) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 2) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1954 := by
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

end Chunk2171

namespace Chunk2172

def targetRow : Rows := [2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 896]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1955⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1955⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1955⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1955⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1955⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1955⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1955⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1955⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1955]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1955) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 291) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 291) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 291) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 99) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 3) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1955 := by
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

end Chunk2172

namespace Chunk2173

def targetRow : Rows := [2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 912]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1956⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1956⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1956⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1956⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 1956⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 10, 9, 11]⟩, 1956⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1956⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 1956⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 10, 8, 9, 11]⟩, 1956⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1956⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 1, 2, 3, 5, 4, 6, 10, 7, 8, 9, 11]⟩, 1956⟩, #v[0, 1, 2, 3, 5, 4, 6, 8, 9, 10, 7, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 1, 2, 3, 5, 6, 4, 10, 7, 8, 9, 11]⟩, 1956⟩, #v[0, 1, 2, 3, 6, 4, 5, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1956⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1956⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1956⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1956⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1956]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1956) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 292) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 292) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 292) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 100) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 4) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1956 := by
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

end Chunk2173

namespace Chunk2174

def targetRow : Rows := [2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 912]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 1956⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 10, 9, 11]⟩, 1956⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1956⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 1956⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 10, 8, 9, 11]⟩, 1956⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1956⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[1, 0, 2, 3, 5, 4, 6, 10, 7, 8, 9, 11]⟩, 1956⟩, #v[1, 0, 2, 3, 5, 4, 6, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[1, 0, 2, 3, 5, 6, 4, 10, 7, 8, 9, 11]⟩, 1956⟩, #v[1, 0, 2, 3, 6, 4, 5, 8, 9, 10, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1956]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1956) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 292) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 292) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 292) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 100) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 4) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1956 := by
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

end Chunk2174

namespace Chunk2175

def targetRow : Rows := [2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 944]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1957⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1957⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1957⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1957⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 1957⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]⟩, 1957⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1957⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 10, 8, 9, 11]⟩, 1957⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 10, 8, 9, 11]⟩, 1957⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1957⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[0, 1, 2, 3, 4, 6, 5, 10, 7, 8, 9, 11]⟩, 1957⟩, #v[0, 1, 2, 3, 4, 6, 5, 8, 9, 10, 7, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[0, 1, 2, 3, 6, 4, 5, 10, 7, 8, 9, 11]⟩, 1957⟩, #v[0, 1, 2, 3, 5, 6, 4, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1957⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1957⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1957⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1957⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1957]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1957) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 293) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 293) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 293) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 101) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 5) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1957 := by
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

end Chunk2175

namespace Chunk2176

def targetRow : Rows := [2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 944]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 1957⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]⟩, 1957⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1957⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 10, 8, 9, 11]⟩, 1957⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 10, 8, 9, 11]⟩, 1957⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1957⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[1, 0, 2, 3, 4, 6, 5, 10, 7, 8, 9, 11]⟩, 1957⟩, #v[1, 0, 2, 3, 4, 6, 5, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[1, 0, 2, 3, 6, 4, 5, 10, 7, 8, 9, 11]⟩, 1957⟩, #v[1, 0, 2, 3, 5, 6, 4, 8, 9, 10, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1957]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1957) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 293) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 293) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 293) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 101) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 5) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1957 := by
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

end Chunk2176

namespace Chunk2177

def targetRow : Rows := [2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1008]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1008], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1958⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1520], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1958⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1776], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1958⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1904], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1958⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1008], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1958⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1520], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 1958⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1776], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 1958⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1904], ⟨#v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 1958⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1958]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1958) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 294) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 294) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 294) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 102) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 6) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1958 := by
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

end Chunk2177

namespace Chunk2178

def targetRow : Rows := [2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1920]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1959⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1959⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1959]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1959) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 295) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 295) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 295) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 103) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 7) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1959 := by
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

end Chunk2178

namespace Chunk2179

def targetRow : Rows := [2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1936]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1936], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1960⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1960⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1960⟩, #v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1936], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1960⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1952], ⟨#v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 1960⟩, #v[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨#v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 1960⟩, #v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1960]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1960) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 296) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 296) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 296) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 104) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 8) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1960 := by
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

end Chunk2179

namespace Chunk2180

def targetRow : Rows := [2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1968]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1968], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1961⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 2000], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1961⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 2016], ⟨#v[0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1961⟩, #v[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 1968], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1961⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 2000], ⟨#v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 1961⟩, #v[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0, 2016], ⟨#v[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 1961⟩, #v[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1961]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1961) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 297) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 297) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 297) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 105) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 9) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1961 := by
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

end Chunk2180

namespace Chunk2181

def targetRow : Rows := [2032, 4080, 1920, 3840, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1920, 3840, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1962⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 3840, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1962⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 4080, 1920, 3840, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1962⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[4080, 2032, 1920, 3840, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1962⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 3840, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 1962⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[4080, 2032, 1920, 3840, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 1962⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1962]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1962) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 298) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 298) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 298) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 106) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 10) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 10) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1962 := by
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

end Chunk2181

namespace Chunk2182

def targetRow : Rows := [2032, 4080, 1920, 3968, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1920, 3968, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1963⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1920, 3968, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1963⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 1920, 3968, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1963⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 1920, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1963⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[2032, 4080, 3968, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1963⟩, #v[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 3968, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1963⟩, #v[0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 4080, 3968, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 3, 2, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1963⟩, #v[0, 1, 3, 2, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 4080, 3968, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 3, 2, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1963⟩, #v[0, 1, 3, 2, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 1920, 3968, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1963⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1920, 3968, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1963⟩, #v[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 1920, 3968, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1963⟩, #v[1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 1920, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1963⟩, #v[1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[4080, 2032, 3968, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1963⟩, #v[1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 3968, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[1, 0, 3, 2, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 1963⟩, #v[1, 0, 3, 2, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[4080, 2032, 3968, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[1, 0, 3, 2, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 1963⟩, #v[1, 0, 3, 2, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[4080, 2032, 3968, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[1, 0, 3, 2, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 1963⟩, #v[1, 0, 3, 2, 4, 5, 6, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1963]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1963) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 299) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 299) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 299) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 107) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 11) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 11) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1963 := by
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

end Chunk2182

namespace Chunk2183

def targetRow : Rows := [2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4080, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1964⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 1964⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[1964]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexRight modelSplit00_52Length (i := 1964) (by decide)]
  unfold modelSplit52_104
  rw [modelIndexLeft modelSplit52_78Length (i := 300) (by decide)]
  unfold modelSplit52_78
  rw [modelIndexLeft modelSplit52_65Length (i := 300) (by decide)]
  unfold modelSplit52_65
  rw [modelIndexRight modelSplit52_58Length (i := 300) (by decide)]
  unfold modelSplit58_65
  rw [modelIndexRight modelSplit58_61Length (i := 108) (by decide)]
  unfold modelSplit61_65
  rw [modelIndexLeft modelSplit61_63Length (i := 12) (by decide)]
  unfold modelSplit61_63
  rw [modelIndexLeft modelLeaf61Length (i := 12) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 1964 := by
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

end Chunk2183

#print axioms Chunk2160.target_located
#print axioms Chunk2160.route_verified
#print axioms Chunk2161.target_located
#print axioms Chunk2161.route_verified
#print axioms Chunk2162.target_located
#print axioms Chunk2162.route_verified
#print axioms Chunk2163.target_located
#print axioms Chunk2163.route_verified
#print axioms Chunk2164.target_located
#print axioms Chunk2164.route_verified
#print axioms Chunk2165.target_located
#print axioms Chunk2165.route_verified
#print axioms Chunk2166.target_located
#print axioms Chunk2166.route_verified
#print axioms Chunk2167.target_located
#print axioms Chunk2167.route_verified
#print axioms Chunk2168.target_located
#print axioms Chunk2168.route_verified
#print axioms Chunk2169.target_located
#print axioms Chunk2169.route_verified
#print axioms Chunk2170.target_located
#print axioms Chunk2170.route_verified
#print axioms Chunk2171.target_located
#print axioms Chunk2171.route_verified
#print axioms Chunk2172.target_located
#print axioms Chunk2172.route_verified
#print axioms Chunk2173.target_located
#print axioms Chunk2173.route_verified
#print axioms Chunk2174.target_located
#print axioms Chunk2174.route_verified
#print axioms Chunk2175.target_located
#print axioms Chunk2175.route_verified
#print axioms Chunk2176.target_located
#print axioms Chunk2176.route_verified
#print axioms Chunk2177.target_located
#print axioms Chunk2177.route_verified
#print axioms Chunk2178.target_located
#print axioms Chunk2178.route_verified
#print axioms Chunk2179.target_located
#print axioms Chunk2179.route_verified
#print axioms Chunk2180.target_located
#print axioms Chunk2180.route_verified
#print axioms Chunk2181.target_located
#print axioms Chunk2181.route_verified
#print axioms Chunk2182.target_located
#print axioms Chunk2182.route_verified
#print axioms Chunk2183.target_located
#print axioms Chunk2183.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
