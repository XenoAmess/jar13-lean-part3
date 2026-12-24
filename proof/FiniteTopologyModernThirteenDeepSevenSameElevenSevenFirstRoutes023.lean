module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0552

def targetRow : Rows := [2032, 1904, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1904, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 528⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1904, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 528⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 1904, 4016, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 528⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 3952, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 528⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 3952, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 528⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[2032, 3952, 1968, 4032, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 2, 1, 3, 4, 5, 7, 6, 9, 10, 8, 11]⟩, 528⟩, #v[0, 2, 1, 3, 4, 5, 7, 6, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[528]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 528) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 528) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 528) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 112) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 112) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 16) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 528 := by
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

end Chunk0552

namespace Chunk0553

def targetRow : Rows := [2032, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 529⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 529⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 529⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[529]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 529) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 529) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 529) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 113) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 113) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 17) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 529 := by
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

end Chunk0553

namespace Chunk0554

def targetRow : Rows := [2032, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 530⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 530⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 530⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 530⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[530]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 530) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 530) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 530) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 114) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 114) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 18) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 530 := by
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

end Chunk0554

namespace Chunk0555

def targetRow : Rows := [2032, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1970]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1970], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 531⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 2004], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 531⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 2024], ⟨#v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 531⟩, #v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 2016], ⟨#v[0, 2, 3, 11, 6, 4, 5, 7, 8, 9, 10, 1]⟩, 531⟩, #v[0, 11, 1, 2, 5, 6, 4, 7, 8, 9, 10, 3]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 2000], ⟨#v[0, 2, 11, 3, 4, 6, 5, 7, 8, 9, 10, 1]⟩, 531⟩, #v[0, 11, 1, 3, 4, 6, 5, 7, 8, 9, 10, 2]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1968], ⟨#v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]⟩, 531⟩, #v[0, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[531]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 531) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 531) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 531) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 115) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 115) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 19) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 531 := by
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

end Chunk0555

namespace Chunk0556

def targetRow : Rows := [2032, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 2033]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 2033], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 532⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[4080, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 2032], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 532⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[532]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 532) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 532) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 532) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 116) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 116) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 20) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 532 := by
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

end Chunk0556

namespace Chunk0557

def targetRow : Rows := [2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 533⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 533⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 533⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[533]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 533) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 533) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 533) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 117) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 117) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 21) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 533 := by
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

end Chunk0557

namespace Chunk0558

def targetRow : Rows := [2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 534⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 534⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 534⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 534⟩, #v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 534⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 3, 2, 1, 6, 5, 4, 7, 8, 9, 10, 11]⟩, 534⟩, #v[0, 3, 2, 1, 6, 5, 4, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[534]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 534) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 534) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 534) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 118) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 118) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 22) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 534 := by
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

end Chunk0558

namespace Chunk0559

def targetRow : Rows := [2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 96]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 96], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 535⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 80], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 535⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 48], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 535⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[535]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 535) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 535) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 535) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 119) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 119) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 23) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 535 := by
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

end Chunk0559

namespace Chunk0560

def targetRow : Rows := [2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 536⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 536⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 536⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 536⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 536⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 3, 2, 5, 4, 6, 8, 7, 9, 10, 11]⟩, 536⟩, #v[0, 1, 3, 2, 5, 4, 6, 8, 7, 9, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 3, 2, 5, 4, 6, 8, 9, 7, 10, 11]⟩, 536⟩, #v[0, 1, 3, 2, 5, 4, 6, 9, 7, 8, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 3, 2, 5, 4, 6, 8, 9, 10, 7, 11]⟩, 536⟩, #v[0, 1, 3, 2, 5, 4, 6, 10, 7, 8, 9, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 536⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 3, 1, 2, 5, 6, 4, 8, 7, 9, 10, 11]⟩, 536⟩, #v[0, 2, 3, 1, 6, 4, 5, 8, 7, 9, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 3, 1, 2, 5, 6, 4, 8, 9, 7, 10, 11]⟩, 536⟩, #v[0, 2, 3, 1, 6, 4, 5, 9, 7, 8, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 3, 1, 2, 5, 6, 4, 8, 9, 10, 7, 11]⟩, 536⟩, #v[0, 2, 3, 1, 6, 4, 5, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[536]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 536) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 536) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 536) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 120) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 120) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 24) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 536 := by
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

end Chunk0560

namespace Chunk0561

def targetRow : Rows := [2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 160]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 537⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 537⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 537⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 2, 1, 3, 4, 6, 5, 8, 7, 9, 10, 11]⟩, 537⟩, #v[0, 2, 1, 3, 4, 6, 5, 8, 7, 9, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 537⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 2, 1, 3, 4, 6, 5, 8, 9, 7, 10, 11]⟩, 537⟩, #v[0, 2, 1, 3, 4, 6, 5, 9, 7, 8, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 537⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 2, 1, 3, 4, 6, 5, 8, 9, 10, 7, 11]⟩, 537⟩, #v[0, 2, 1, 3, 4, 6, 5, 10, 7, 8, 9, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 537⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 192], ⟨#v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 537⟩, #v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[0, 1, 3, 2, 5, 4, 6, 8, 7, 9, 10, 11]⟩, 537⟩, #v[0, 1, 3, 2, 5, 4, 6, 8, 7, 9, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 2, 3, 1, 6, 4, 5, 8, 7, 9, 10, 11]⟩, 537⟩, #v[0, 3, 1, 2, 5, 6, 4, 8, 7, 9, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 1, 3, 2, 5, 4, 6, 8, 9, 7, 10, 11]⟩, 537⟩, #v[0, 1, 3, 2, 5, 4, 6, 9, 7, 8, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 2, 3, 1, 6, 4, 5, 8, 9, 7, 10, 11]⟩, 537⟩, #v[0, 3, 1, 2, 5, 6, 4, 9, 7, 8, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 1, 3, 2, 5, 4, 6, 8, 9, 10, 7, 11]⟩, 537⟩, #v[0, 1, 3, 2, 5, 4, 6, 10, 7, 8, 9, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 2, 3, 1, 6, 4, 5, 8, 9, 10, 7, 11]⟩, 537⟩, #v[0, 3, 1, 2, 5, 6, 4, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[537]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 537) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 537) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 537) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 121) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 121) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 537 := by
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

end Chunk0561

namespace Chunk0562

def targetRow : Rows := [2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 160]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 144], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 537⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 160], ⟨#v[0, 3, 2, 1, 6, 5, 4, 7, 8, 9, 10, 11]⟩, 537⟩, #v[0, 3, 2, 1, 6, 5, 4, 7, 8, 9, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 272], ⟨#v[0, 3, 1, 2, 5, 6, 4, 8, 7, 9, 10, 11]⟩, 537⟩, #v[0, 2, 3, 1, 6, 4, 5, 8, 7, 9, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 288], ⟨#v[0, 3, 2, 1, 6, 5, 4, 8, 7, 9, 10, 11]⟩, 537⟩, #v[0, 3, 2, 1, 6, 5, 4, 8, 7, 9, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 528], ⟨#v[0, 3, 1, 2, 5, 6, 4, 8, 9, 7, 10, 11]⟩, 537⟩, #v[0, 2, 3, 1, 6, 4, 5, 9, 7, 8, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 544], ⟨#v[0, 3, 2, 1, 6, 5, 4, 8, 9, 7, 10, 11]⟩, 537⟩, #v[0, 3, 2, 1, 6, 5, 4, 9, 7, 8, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1040], ⟨#v[0, 3, 1, 2, 5, 6, 4, 8, 9, 10, 7, 11]⟩, 537⟩, #v[0, 2, 3, 1, 6, 4, 5, 10, 7, 8, 9, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1056], ⟨#v[0, 3, 2, 1, 6, 5, 4, 8, 9, 10, 7, 11]⟩, 537⟩, #v[0, 3, 2, 1, 6, 5, 4, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[537]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 537) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 537) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 537) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 121) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 121) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 25) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 537 := by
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

end Chunk0562

namespace Chunk0563

def targetRow : Rows := [2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 224]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 224], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 538⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 352], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩, 538⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 608], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩, 538⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1120], ⟨#v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩, 538⟩, #v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 208], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 538⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 336], ⟨#v[0, 1, 3, 2, 5, 4, 6, 8, 7, 9, 10, 11]⟩, 538⟩, #v[0, 1, 3, 2, 5, 4, 6, 8, 7, 9, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 592], ⟨#v[0, 1, 3, 2, 5, 4, 6, 8, 9, 7, 10, 11]⟩, 538⟩, #v[0, 1, 3, 2, 5, 4, 6, 9, 7, 8, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1104], ⟨#v[0, 1, 3, 2, 5, 4, 6, 8, 9, 10, 7, 11]⟩, 538⟩, #v[0, 1, 3, 2, 5, 4, 6, 10, 7, 8, 9, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 176], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 538⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 304], ⟨#v[0, 3, 1, 2, 5, 6, 4, 8, 7, 9, 10, 11]⟩, 538⟩, #v[0, 2, 3, 1, 6, 4, 5, 8, 7, 9, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 560], ⟨#v[0, 3, 1, 2, 5, 6, 4, 8, 9, 7, 10, 11]⟩, 538⟩, #v[0, 2, 3, 1, 6, 4, 5, 9, 7, 8, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1072], ⟨#v[0, 3, 1, 2, 5, 6, 4, 8, 9, 10, 7, 11]⟩, 538⟩, #v[0, 2, 3, 1, 6, 4, 5, 10, 7, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[538]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 538) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 538) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 538) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 122) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 122) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 26) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 538 := by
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

end Chunk0563

namespace Chunk0564

def targetRow : Rows := [2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 384]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 539⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 539⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 539⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 539⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 539⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 539⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 539⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 539⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 3, 2, 5, 4, 6, 9, 7, 8, 10, 11]⟩, 539⟩, #v[0, 1, 3, 2, 5, 4, 6, 8, 9, 7, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 539⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 10, 8, 9, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 3, 2, 5, 4, 6, 9, 7, 10, 8, 11]⟩, 539⟩, #v[0, 1, 3, 2, 5, 4, 6, 8, 10, 7, 9, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 3, 2, 5, 4, 6, 9, 10, 7, 8, 11]⟩, 539⟩, #v[0, 1, 3, 2, 5, 4, 6, 9, 10, 7, 8, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 539⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 539⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 3, 1, 2, 5, 6, 4, 9, 7, 8, 10, 11]⟩, 539⟩, #v[0, 2, 3, 1, 6, 4, 5, 8, 9, 7, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 9, 10, 8, 11]⟩, 539⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[539]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 539) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 539) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 539) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 123) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 123) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 539 := by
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

end Chunk0564

namespace Chunk0565

def targetRow : Rows := [2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 384]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 3, 1, 2, 5, 6, 4, 9, 7, 10, 8, 11]⟩, 539⟩, #v[0, 2, 3, 1, 6, 4, 5, 8, 10, 7, 9, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 3, 1, 2, 5, 6, 4, 9, 10, 7, 8, 11]⟩, 539⟩, #v[0, 2, 3, 1, 6, 4, 5, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[539]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 539) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 539) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 539) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 123) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 123) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 27) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 539 := by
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

end Chunk0565

namespace Chunk0566

def targetRow : Rows := [2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 416]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 540⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 540⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 540⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 9, 8, 10, 11]⟩, 540⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 9, 8, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 540⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 2, 1, 3, 4, 6, 5, 9, 7, 8, 10, 11]⟩, 540⟩, #v[0, 2, 1, 3, 4, 6, 5, 8, 9, 7, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 540⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 9, 10, 8, 11]⟩, 540⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 10, 8, 9, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 540⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 2, 1, 3, 4, 6, 5, 9, 7, 10, 8, 11]⟩, 540⟩, #v[0, 2, 1, 3, 4, 6, 5, 8, 10, 7, 9, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 540⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 2, 1, 3, 4, 6, 5, 9, 10, 7, 8, 11]⟩, 540⟩, #v[0, 2, 1, 3, 4, 6, 5, 9, 10, 7, 8, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 540⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 448], ⟨#v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 540⟩, #v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 540⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 704], ⟨#v[0, 2, 3, 1, 6, 4, 5, 7, 9, 8, 10, 11]⟩, 540⟩, #v[0, 3, 1, 2, 5, 6, 4, 7, 9, 8, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[540]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 540) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 540) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 540) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 124) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 124) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 540 := by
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

end Chunk0566

namespace Chunk0567

def targetRow : Rows := [2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 416]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 1, 3, 2, 5, 4, 6, 9, 7, 8, 10, 11]⟩, 540⟩, #v[0, 1, 3, 2, 5, 4, 6, 8, 9, 7, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 2, 3, 1, 6, 4, 5, 9, 7, 8, 10, 11]⟩, 540⟩, #v[0, 3, 1, 2, 5, 6, 4, 8, 9, 7, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 540⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 10, 8, 9, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1216], ⟨#v[0, 2, 3, 1, 6, 4, 5, 7, 9, 10, 8, 11]⟩, 540⟩, #v[0, 3, 1, 2, 5, 6, 4, 7, 10, 8, 9, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 1, 3, 2, 5, 4, 6, 9, 7, 10, 8, 11]⟩, 540⟩, #v[0, 1, 3, 2, 5, 4, 6, 8, 10, 7, 9, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 2, 3, 1, 6, 4, 5, 9, 7, 10, 8, 11]⟩, 540⟩, #v[0, 3, 1, 2, 5, 6, 4, 8, 10, 7, 9, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 1, 3, 2, 5, 4, 6, 9, 10, 7, 8, 11]⟩, 540⟩, #v[0, 1, 3, 2, 5, 4, 6, 9, 10, 7, 8, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 2, 3, 1, 6, 4, 5, 9, 10, 7, 8, 11]⟩, 540⟩, #v[0, 3, 1, 2, 5, 6, 4, 9, 10, 7, 8, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 400], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 540⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 416], ⟨#v[0, 3, 2, 1, 6, 5, 4, 7, 8, 9, 10, 11]⟩, 540⟩, #v[0, 3, 2, 1, 6, 5, 4, 7, 8, 9, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 656], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 540⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 672], ⟨#v[0, 3, 2, 1, 6, 5, 4, 7, 9, 8, 10, 11]⟩, 540⟩, #v[0, 3, 2, 1, 6, 5, 4, 7, 9, 8, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 3, 1, 2, 5, 6, 4, 9, 7, 8, 10, 11]⟩, 540⟩, #v[0, 2, 3, 1, 6, 4, 5, 8, 9, 7, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 3, 2, 1, 6, 5, 4, 9, 7, 8, 10, 11]⟩, 540⟩, #v[0, 3, 2, 1, 6, 5, 4, 8, 9, 7, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1168], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 9, 10, 8, 11]⟩, 540⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 10, 8, 9, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1184], ⟨#v[0, 3, 2, 1, 6, 5, 4, 7, 9, 10, 8, 11]⟩, 540⟩, #v[0, 3, 2, 1, 6, 5, 4, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[540]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 540) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 540) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 540) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 124) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 124) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 540 := by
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

end Chunk0567

namespace Chunk0568

def targetRow : Rows := [2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 416]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 3, 1, 2, 5, 6, 4, 9, 7, 10, 8, 11]⟩, 540⟩, #v[0, 2, 3, 1, 6, 4, 5, 8, 10, 7, 9, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 3, 2, 1, 6, 5, 4, 9, 7, 10, 8, 11]⟩, 540⟩, #v[0, 3, 2, 1, 6, 5, 4, 8, 10, 7, 9, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 3, 1, 2, 5, 6, 4, 9, 10, 7, 8, 11]⟩, 540⟩, #v[0, 2, 3, 1, 6, 4, 5, 9, 10, 7, 8, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 3, 2, 1, 6, 5, 4, 9, 10, 7, 8, 11]⟩, 540⟩, #v[0, 3, 2, 1, 6, 5, 4, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[540]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 540) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 540) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 540) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 124) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 124) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 28) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 540 := by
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

end Chunk0568

namespace Chunk0569

def targetRow : Rows := [2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 480]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 480], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 541⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 736], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 541⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 864], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10, 11]⟩, 541⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1248], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 541⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1376], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8, 11]⟩, 541⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 10, 7, 9, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1632], ⟨#v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]⟩, 541⟩, #v[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 464], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 541⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 720], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11]⟩, 541⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 9, 8, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 848], ⟨#v[0, 1, 3, 2, 5, 4, 6, 9, 7, 8, 10, 11]⟩, 541⟩, #v[0, 1, 3, 2, 5, 4, 6, 8, 9, 7, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1232], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 9, 10, 8, 11]⟩, 541⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 10, 8, 9, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1360], ⟨#v[0, 1, 3, 2, 5, 4, 6, 9, 7, 10, 8, 11]⟩, 541⟩, #v[0, 1, 3, 2, 5, 4, 6, 8, 10, 7, 9, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1616], ⟨#v[0, 1, 3, 2, 5, 4, 6, 9, 10, 7, 8, 11]⟩, 541⟩, #v[0, 1, 3, 2, 5, 4, 6, 9, 10, 7, 8, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 432], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 541⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 688], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 9, 8, 10, 11]⟩, 541⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 9, 8, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 3, 1, 2, 5, 6, 4, 9, 7, 8, 10, 11]⟩, 541⟩, #v[0, 2, 3, 1, 6, 4, 5, 8, 9, 7, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1200], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 9, 10, 8, 11]⟩, 541⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[541]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 541) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 541) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 541) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 125) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 125) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 541 := by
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

end Chunk0569

namespace Chunk0570

def targetRow : Rows := [2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 480]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 3, 1, 2, 5, 6, 4, 9, 7, 10, 8, 11]⟩, 541⟩, #v[0, 2, 3, 1, 6, 4, 5, 8, 10, 7, 9, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 3, 1, 2, 5, 6, 4, 9, 10, 7, 8, 11]⟩, 541⟩, #v[0, 2, 3, 1, 6, 4, 5, 9, 10, 7, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[541]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 541) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 541) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 541) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 125) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 125) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 29) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 541 := by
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

end Chunk0570

namespace Chunk0571

def targetRow : Rows := [2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 896]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 542⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 542⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 542⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 542⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 542⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 542⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 542⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 9, 10, 8, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 3, 2, 5, 4, 6, 10, 7, 8, 9, 11]⟩, 542⟩, #v[0, 1, 3, 2, 5, 4, 6, 8, 9, 10, 7, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 542⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 10, 9, 11]⟩, 542⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 10, 9, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 10, 8, 9, 11]⟩, 542⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 9, 10, 8, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 3, 1, 2, 5, 6, 4, 10, 7, 8, 9, 11]⟩, 542⟩, #v[0, 2, 3, 1, 6, 4, 5, 8, 9, 10, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[542]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 542) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 542) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 542) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 126) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 126) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 30) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 542 := by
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

end Chunk0571

namespace Chunk0572

def targetRow : Rows := [2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 928]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 543⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 543⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 543⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩, 543⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 543⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 2, 1, 3, 4, 6, 5, 7, 10, 8, 9, 11]⟩, 543⟩, #v[0, 2, 1, 3, 4, 6, 5, 7, 9, 10, 8, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 543⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 2, 1, 3, 4, 6, 5, 10, 7, 8, 9, 11]⟩, 543⟩, #v[0, 2, 1, 3, 4, 6, 5, 8, 9, 10, 7, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 543⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]⟩, 543⟩, #v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 543⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 2, 3, 1, 6, 4, 5, 7, 8, 10, 9, 11]⟩, 543⟩, #v[0, 3, 1, 2, 5, 6, 4, 7, 8, 10, 9, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 543⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 9, 10, 8, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 2, 3, 1, 6, 4, 5, 7, 10, 8, 9, 11]⟩, 543⟩, #v[0, 3, 1, 2, 5, 6, 4, 7, 9, 10, 8, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[0, 1, 3, 2, 5, 4, 6, 10, 7, 8, 9, 11]⟩, 543⟩, #v[0, 1, 3, 2, 5, 4, 6, 8, 9, 10, 7, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 2, 3, 1, 6, 4, 5, 10, 7, 8, 9, 11]⟩, 543⟩, #v[0, 3, 1, 2, 5, 6, 4, 8, 9, 10, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[543]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 543) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 543) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 543) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 127) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 127) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 543 := by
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

end Chunk0572

namespace Chunk0573

def targetRow : Rows := [2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 928]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 912], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 543⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 928], ⟨#v[0, 3, 2, 1, 6, 5, 4, 7, 8, 9, 10, 11]⟩, 543⟩, #v[0, 3, 2, 1, 6, 5, 4, 7, 8, 9, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1424], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 10, 9, 11]⟩, 543⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 10, 9, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1440], ⟨#v[0, 3, 2, 1, 6, 5, 4, 7, 8, 10, 9, 11]⟩, 543⟩, #v[0, 3, 2, 1, 6, 5, 4, 7, 8, 10, 9, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1680], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 10, 8, 9, 11]⟩, 543⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 9, 10, 8, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1696], ⟨#v[0, 3, 2, 1, 6, 5, 4, 7, 10, 8, 9, 11]⟩, 543⟩, #v[0, 3, 2, 1, 6, 5, 4, 7, 9, 10, 8, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[0, 3, 1, 2, 5, 6, 4, 10, 7, 8, 9, 11]⟩, 543⟩, #v[0, 2, 3, 1, 6, 4, 5, 8, 9, 10, 7, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 3, 2, 1, 6, 5, 4, 10, 7, 8, 9, 11]⟩, 543⟩, #v[0, 3, 2, 1, 6, 5, 4, 8, 9, 10, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[543]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 543) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 543) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 543) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 127) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 127) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexLeft modelLeaf16Length (i := 31) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 543 := by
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

end Chunk0573

namespace Chunk0574

def targetRow : Rows := [2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 992]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 992], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 544⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1504], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 544⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1760], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 544⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩, 544⟩, #v[0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 976], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 544⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1488], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 10, 9, 11]⟩, 544⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 10, 9, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1744], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 10, 8, 9, 11]⟩, 544⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 9, 10, 8, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1872], ⟨#v[0, 1, 3, 2, 5, 4, 6, 10, 7, 8, 9, 11]⟩, 544⟩, #v[0, 1, 3, 2, 5, 4, 6, 8, 9, 10, 7, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 944], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 544⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1456], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 10, 9, 11]⟩, 544⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 10, 9, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1712], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 10, 8, 9, 11]⟩, 544⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 9, 10, 8, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1840], ⟨#v[0, 3, 1, 2, 5, 6, 4, 10, 7, 8, 9, 11]⟩, 544⟩, #v[0, 2, 3, 1, 6, 4, 5, 8, 9, 10, 7, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[544]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 544) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 544) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 544) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 128) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 128) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexRight modelLeaf16Length (i := 32) (by decide)]
  unfold modelSplit17_19
  rw [modelIndexLeft modelLeaf17Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 544 := by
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

end Chunk0574

namespace Chunk0575

def targetRow : Rows := [2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1920]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 1968, 2000, 4064, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 545⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 1968, 4048, 2016, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 545⟩, #v[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4016, 2000, 2016, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10, 11]⟩, 545⟩, #v[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[545]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 545) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 545) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 545) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexLeft modelSplit13_19Length (i := 129) (by decide)]
  unfold modelSplit13_19
  rw [modelIndexRight modelSplit13_16Length (i := 129) (by decide)]
  unfold modelSplit16_19
  rw [modelIndexRight modelLeaf16Length (i := 33) (by decide)]
  unfold modelSplit17_19
  rw [modelIndexLeft modelLeaf17Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 545 := by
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

end Chunk0575

#print axioms Chunk0552.target_located
#print axioms Chunk0552.route_verified
#print axioms Chunk0553.target_located
#print axioms Chunk0553.route_verified
#print axioms Chunk0554.target_located
#print axioms Chunk0554.route_verified
#print axioms Chunk0555.target_located
#print axioms Chunk0555.route_verified
#print axioms Chunk0556.target_located
#print axioms Chunk0556.route_verified
#print axioms Chunk0557.target_located
#print axioms Chunk0557.route_verified
#print axioms Chunk0558.target_located
#print axioms Chunk0558.route_verified
#print axioms Chunk0559.target_located
#print axioms Chunk0559.route_verified
#print axioms Chunk0560.target_located
#print axioms Chunk0560.route_verified
#print axioms Chunk0561.target_located
#print axioms Chunk0561.route_verified
#print axioms Chunk0562.target_located
#print axioms Chunk0562.route_verified
#print axioms Chunk0563.target_located
#print axioms Chunk0563.route_verified
#print axioms Chunk0564.target_located
#print axioms Chunk0564.route_verified
#print axioms Chunk0565.target_located
#print axioms Chunk0565.route_verified
#print axioms Chunk0566.target_located
#print axioms Chunk0566.route_verified
#print axioms Chunk0567.target_located
#print axioms Chunk0567.route_verified
#print axioms Chunk0568.target_located
#print axioms Chunk0568.route_verified
#print axioms Chunk0569.target_located
#print axioms Chunk0569.route_verified
#print axioms Chunk0570.target_located
#print axioms Chunk0570.route_verified
#print axioms Chunk0571.target_located
#print axioms Chunk0571.route_verified
#print axioms Chunk0572.target_located
#print axioms Chunk0572.route_verified
#print axioms Chunk0573.target_located
#print axioms Chunk0573.route_verified
#print axioms Chunk0574.target_located
#print axioms Chunk0574.route_verified
#print axioms Chunk0575.target_located
#print axioms Chunk0575.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
