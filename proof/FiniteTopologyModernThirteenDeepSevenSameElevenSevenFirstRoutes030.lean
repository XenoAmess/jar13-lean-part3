module

public import FiniteTopologyModernThirteenDeepSevenSameElevenSevenFirstRouteModels
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Chunk0720

def targetRow : Rows := [2032, 2032, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 832]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 690⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 690⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 690⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 690⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[2032, 2032, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 690⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 2032, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 10, 8, 9, 11]⟩, 690⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 9, 10, 8, 11]), (⟨[2032, 2032, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 784], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 690⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2032, 2032, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 800], ⟨#v[0, 1, 3, 2, 7, 6, 4, 5, 8, 9, 10, 11]⟩, 690⟩, #v[0, 1, 3, 2, 6, 7, 5, 4, 8, 9, 10, 11]), (⟨[2032, 2032, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1296], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 10, 9, 11]⟩, 690⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 10, 9, 11]), (⟨[2032, 2032, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1312], ⟨#v[0, 1, 3, 2, 7, 6, 4, 5, 8, 10, 9, 11]⟩, 690⟩, #v[0, 1, 3, 2, 6, 7, 5, 4, 8, 10, 9, 11]), (⟨[2032, 2032, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1552], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 10, 8, 9, 11]⟩, 690⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 9, 10, 8, 11]), (⟨[2032, 2032, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1568], ⟨#v[0, 1, 3, 2, 7, 6, 4, 5, 10, 8, 9, 11]⟩, 690⟩, #v[0, 1, 3, 2, 6, 7, 5, 4, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[690]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 690) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 690) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 690) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 274) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexLeft modelSplit19_22Length (i := 82) (by decide)]
  unfold modelSplit19_22
  rw [modelIndexRight modelLeaf19Length (i := 82) (by decide)]
  unfold modelSplit20_22
  rw [modelIndexRight modelLeaf20Length (i := 50) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 690 := by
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

end Chunk0720

namespace Chunk0721

def targetRow : Rows := [2032, 2032, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 960]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 960], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 691⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1472], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 691⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1728], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 691⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 2032, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 816], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 691⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2032, 2032, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1328], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 10, 9, 11]⟩, 691⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 10, 9, 11]), (⟨[2032, 2032, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1584], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 10, 8, 9, 11]⟩, 691⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[691]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 691) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 691) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 691) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 275) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexLeft modelSplit19_22Length (i := 83) (by decide)]
  unfold modelSplit19_22
  rw [modelIndexRight modelLeaf19Length (i := 83) (by decide)]
  unfold modelSplit20_22
  rw [modelIndexRight modelLeaf20Length (i := 51) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 691 := by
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

end Chunk0721

namespace Chunk0722

def targetRow : Rows := [2032, 2032, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1792]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 692⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 692⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[692]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 692) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 692) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 692) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 276) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexLeft modelSplit19_22Length (i := 84) (by decide)]
  unfold modelSplit19_22
  rw [modelIndexRight modelLeaf19Length (i := 84) (by decide)]
  unfold modelSplit20_22
  rw [modelIndexRight modelLeaf20Length (i := 52) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 692 := by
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

end Chunk0722

namespace Chunk0723

def targetRow : Rows := [2032, 2032, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1856]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 693⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1840, 4032, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 693⟩, #v[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1808], ⟨#v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]⟩, 693⟩, #v[0, 1, 3, 2, 6, 7, 4, 5, 8, 9, 10, 11]), (⟨[2032, 2032, 3888, 1984, 0, 0, 0, 0, 0, 0, 0, 1824], ⟨#v[0, 1, 3, 2, 7, 6, 4, 5, 8, 9, 10, 11]⟩, 693⟩, #v[0, 1, 3, 2, 6, 7, 5, 4, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[693]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 693) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 693) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 693) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 277) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexLeft modelSplit19_22Length (i := 85) (by decide)]
  unfold modelSplit19_22
  rw [modelIndexRight modelLeaf19Length (i := 85) (by decide)]
  unfold modelSplit20_22
  rw [modelIndexRight modelLeaf20Length (i := 53) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 693 := by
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

end Chunk0723

namespace Chunk0724

def targetRow : Rows := [2032, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 694⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩, 694⟩, #v[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[694]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 694) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 694) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 694) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 278) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexLeft modelSplit19_22Length (i := 86) (by decide)]
  unfold modelSplit19_22
  rw [modelIndexRight modelLeaf19Length (i := 86) (by decide)]
  unfold modelSplit20_22
  rw [modelIndexRight modelLeaf20Length (i := 54) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 694 := by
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

end Chunk0724

namespace Chunk0725

def targetRow : Rows := [2032, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 64]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 695⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 695⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[695]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 695) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 695) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 695) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 279) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexLeft modelSplit19_22Length (i := 87) (by decide)]
  unfold modelSplit19_22
  rw [modelIndexRight modelLeaf19Length (i := 87) (by decide)]
  unfold modelSplit20_22
  rw [modelIndexRight modelLeaf20Length (i := 55) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 695 := by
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

end Chunk0725

namespace Chunk0726

def targetRow : Rows := [2032, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 696⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 696⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 696⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[696]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 696) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 696) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 696) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 280) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexLeft modelSplit19_22Length (i := 88) (by decide)]
  unfold modelSplit19_22
  rw [modelIndexRight modelLeaf19Length (i := 88) (by decide)]
  unfold modelSplit20_22
  rw [modelIndexRight modelLeaf20Length (i := 56) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 696 := by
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

end Chunk0726

namespace Chunk0727

def targetRow : Rows := [2032, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1860]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1860], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 697⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 1928], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 697⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 1856, 3968, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 3, 11, 4, 5, 7, 6, 8, 9, 10, 2]⟩, 697⟩, #v[0, 1, 11, 2, 4, 5, 7, 6, 8, 9, 10, 3]), (⟨[2032, 2032, 3904, 1920, 0, 0, 0, 0, 0, 0, 0, 1856], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 697⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[697]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 697) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 697) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 697) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 281) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexLeft modelSplit19_22Length (i := 89) (by decide)]
  unfold modelSplit19_22
  rw [modelIndexRight modelLeaf19Length (i := 89) (by decide)]
  unfold modelSplit20_22
  rw [modelIndexRight modelLeaf20Length (i := 57) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 697 := by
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

end Chunk0727

namespace Chunk0728

def targetRow : Rows := [2032, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 2033]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 2033], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 698⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 2034], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 698⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 2032], ⟨#v[1, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 698⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[4080, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0, 2032], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 698⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[698]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 698) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 698) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 698) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 282) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexLeft modelSplit19_22Length (i := 90) (by decide)]
  unfold modelSplit19_22
  rw [modelIndexRight modelLeaf19Length (i := 90) (by decide)]
  unfold modelSplit20_22
  rw [modelIndexRight modelLeaf20Length (i := 58) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 698 := by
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

end Chunk0728

namespace Chunk0729

def targetRow : Rows := [2032, 2032, 1856, 3968, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1856, 3968, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 699⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 3904, 1920, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 699⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[699]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 699) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 699) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 699) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 283) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexLeft modelSplit19_22Length (i := 91) (by decide)]
  unfold modelSplit19_22
  rw [modelIndexRight modelLeaf19Length (i := 91) (by decide)]
  unfold modelSplit20_22
  rw [modelIndexRight modelLeaf20Length (i := 59) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 699 := by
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

end Chunk0729

namespace Chunk0730

def targetRow : Rows := [2032, 2032, 1856, 3968, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1856, 3968, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 700⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 3904, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 700⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[700]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 700) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 700) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 700) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 284) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexLeft modelSplit19_22Length (i := 92) (by decide)]
  unfold modelSplit19_22
  rw [modelIndexRight modelLeaf19Length (i := 92) (by decide)]
  unfold modelSplit20_22
  rw [modelIndexRight modelLeaf20Length (i := 60) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 700 := by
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

end Chunk0730

namespace Chunk0731

def targetRow : Rows := [2032, 2032, 1856, 3968, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1856, 3968, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 701⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1856, 3968, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 701⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 1856, 3968, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 701⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 3904, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 701⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 3904, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 701⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[2032, 2032, 3904, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 9, 10, 8, 11]⟩, 701⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[701]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 701) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 701) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 701) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 285) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexLeft modelSplit19_22Length (i := 93) (by decide)]
  unfold modelSplit19_22
  rw [modelIndexRight modelLeaf19Length (i := 93) (by decide)]
  unfold modelSplit20_22
  rw [modelIndexRight modelLeaf20Length (i := 61) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 701 := by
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

end Chunk0731

namespace Chunk0732

def targetRow : Rows := [2032, 2032, 1856, 3968, 0, 0, 0, 0, 0, 0, 0, 384]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1856, 3968, 0, 0, 0, 0, 0, 0, 0, 384], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 702⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1856, 3968, 0, 0, 0, 0, 0, 0, 0, 640], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 702⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 1856, 3968, 0, 0, 0, 0, 0, 0, 0, 1152], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 702⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]), (⟨[2032, 2032, 3904, 1920, 0, 0, 0, 0, 0, 0, 0, 320], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 702⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 3904, 1920, 0, 0, 0, 0, 0, 0, 0, 576], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 9, 8, 10, 11]⟩, 702⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 9, 8, 10, 11]), (⟨[2032, 2032, 3904, 1920, 0, 0, 0, 0, 0, 0, 0, 1088], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 9, 10, 8, 11]⟩, 702⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[702]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 702) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 702) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 702) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 286) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexLeft modelSplit19_22Length (i := 94) (by decide)]
  unfold modelSplit19_22
  rw [modelIndexRight modelLeaf19Length (i := 94) (by decide)]
  unfold modelSplit20_22
  rw [modelIndexRight modelLeaf20Length (i := 62) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 702 := by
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

end Chunk0732

namespace Chunk0733

def targetRow : Rows := [2032, 2032, 1856, 3968, 0, 0, 0, 0, 0, 0, 0, 768]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1856, 3968, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 703⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1856, 3968, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 703⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 1856, 3968, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 703⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 2032, 3904, 1920, 0, 0, 0, 0, 0, 0, 0, 768], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 703⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 3904, 1920, 0, 0, 0, 0, 0, 0, 0, 1280], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 703⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[2032, 2032, 3904, 1920, 0, 0, 0, 0, 0, 0, 0, 1536], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 10, 8, 9, 11]⟩, 703⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[703]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 703) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 703) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 703) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 287) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexLeft modelSplit19_22Length (i := 95) (by decide)]
  unfold modelSplit19_22
  rw [modelIndexRight modelLeaf19Length (i := 95) (by decide)]
  unfold modelSplit20_22
  rw [modelIndexRight modelLeaf20Length (i := 63) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 703 := by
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

end Chunk0733

namespace Chunk0734

def targetRow : Rows := [2032, 2032, 1856, 3968, 0, 0, 0, 0, 0, 0, 0, 896]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1856, 3968, 0, 0, 0, 0, 0, 0, 0, 896], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 704⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1856, 3968, 0, 0, 0, 0, 0, 0, 0, 1408], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩, 704⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]), (⟨[2032, 2032, 1856, 3968, 0, 0, 0, 0, 0, 0, 0, 1664], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩, 704⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]), (⟨[2032, 2032, 3904, 1920, 0, 0, 0, 0, 0, 0, 0, 832], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 704⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]), (⟨[2032, 2032, 3904, 1920, 0, 0, 0, 0, 0, 0, 0, 1344], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 8, 10, 9, 11]⟩, 704⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 8, 10, 9, 11]), (⟨[2032, 2032, 3904, 1920, 0, 0, 0, 0, 0, 0, 0, 1600], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 10, 8, 9, 11]⟩, 704⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 9, 10, 8, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[704]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 704) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 704) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 704) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 288) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 96) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexLeft modelSplit22_24Length (i := 0) (by decide)]
  unfold modelSplit22_24
  rw [modelIndexLeft modelLeaf22Length (i := 0) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 704 := by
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

end Chunk0734

namespace Chunk0735

def targetRow : Rows := [2032, 2032, 1856, 3968, 0, 0, 0, 0, 0, 0, 0, 1792]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1856, 3968, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 705⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 3904, 1920, 0, 0, 0, 0, 0, 0, 0, 1792], ⟨#v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]⟩, 705⟩, #v[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[705]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 705) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 705) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 705) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 289) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 97) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexLeft modelSplit22_24Length (i := 1) (by decide)]
  unfold modelSplit22_24
  rw [modelIndexLeft modelLeaf22Length (i := 1) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 705 := by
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

end Chunk0735

namespace Chunk0736

def targetRow : Rows := [2032, 2032, 1888, 1920, 0, 0, 0, 0, 0, 0, 0, 16]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1888, 1920, 0, 0, 0, 0, 0, 0, 0, 16], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 706⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[706]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 706) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 706) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 706) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 290) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 98) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexLeft modelSplit22_24Length (i := 2) (by decide)]
  unfold modelSplit22_24
  rw [modelIndexLeft modelLeaf22Length (i := 2) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 706 := by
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

end Chunk0736

namespace Chunk0737

def targetRow : Rows := [2032, 2032, 1888, 1920, 0, 0, 0, 0, 0, 0, 0, 32]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1888, 1920, 0, 0, 0, 0, 0, 0, 0, 32], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 707⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1888, 1920, 0, 0, 0, 0, 0, 0, 0, 64], ⟨#v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩, 707⟩, #v[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[707]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 707) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 707) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 707) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 291) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 99) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexLeft modelSplit22_24Length (i := 3) (by decide)]
  unfold modelSplit22_24
  rw [modelIndexLeft modelLeaf22Length (i := 3) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 707 := by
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

end Chunk0737

namespace Chunk0738

def targetRow : Rows := [2032, 2032, 1888, 1920, 0, 0, 0, 0, 0, 0, 0, 128]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1888, 1920, 0, 0, 0, 0, 0, 0, 0, 128], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 708⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[708]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 708) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 708) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 708) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 292) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 100) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexLeft modelSplit22_24Length (i := 4) (by decide)]
  unfold modelSplit22_24
  rw [modelIndexLeft modelLeaf22Length (i := 4) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 708 := by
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

end Chunk0738

namespace Chunk0739

def targetRow : Rows := [2032, 2032, 1888, 1920, 0, 0, 0, 0, 0, 0, 0, 256]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1888, 1920, 0, 0, 0, 0, 0, 0, 0, 256], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 709⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1888, 1920, 0, 0, 0, 0, 0, 0, 0, 512], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩, 709⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]), (⟨[2032, 2032, 1888, 1920, 0, 0, 0, 0, 0, 0, 0, 1024], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩, 709⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[709]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 709) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 709) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 709) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 293) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 101) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexLeft modelSplit22_24Length (i := 5) (by decide)]
  unfold modelSplit22_24
  rw [modelIndexLeft modelLeaf22Length (i := 5) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 709 := by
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

end Chunk0739

namespace Chunk0740

def targetRow : Rows := [2032, 2032, 1888, 1920, 0, 0, 0, 0, 0, 0, 0, 1892]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1888, 1920, 0, 0, 0, 0, 0, 0, 0, 1892], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 710⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 3936, 1920, 0, 0, 0, 0, 0, 0, 0, 1888], ⟨#v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2]⟩, 710⟩, #v[0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10, 2])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[710]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 710) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 710) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 710) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 294) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 102) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexLeft modelSplit22_24Length (i := 6) (by decide)]
  unfold modelSplit22_24
  rw [modelIndexLeft modelLeaf22Length (i := 6) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 710 := by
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

end Chunk0740

namespace Chunk0741

def targetRow : Rows := [2032, 2032, 1888, 1920, 0, 0, 0, 0, 0, 0, 0, 1928]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1888, 1920, 0, 0, 0, 0, 0, 0, 0, 1928], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 711⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1888, 3968, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨#v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 10, 3]⟩, 711⟩, #v[0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 10, 3])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[711]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 711) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 711) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 711) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 295) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 103) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexLeft modelSplit22_24Length (i := 7) (by decide)]
  unfold modelSplit22_24
  rw [modelIndexLeft modelLeaf22Length (i := 7) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 711 := by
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

end Chunk0741

namespace Chunk0742

def targetRow : Rows := [2032, 2032, 1888, 1920, 0, 0, 0, 0, 0, 0, 0, 2033]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1888, 1920, 0, 0, 0, 0, 0, 0, 0, 2033], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 712⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 2032, 1888, 1920, 0, 0, 0, 0, 0, 0, 0, 2034], ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 712⟩, #v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), (⟨[2032, 4080, 1888, 1920, 0, 0, 0, 0, 0, 0, 0, 2032], ⟨#v[1, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 712⟩, #v[11, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1]), (⟨[4080, 2032, 1888, 1920, 0, 0, 0, 0, 0, 0, 0, 2032], ⟨#v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0]⟩, 712⟩, #v[11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[712]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 712) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 712) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 712) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 296) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 104) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexLeft modelSplit22_24Length (i := 8) (by decide)]
  unfold modelSplit22_24
  rw [modelIndexLeft modelLeaf22Length (i := 8) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 712 := by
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

end Chunk0742

namespace Chunk0743

def targetRow : Rows := [2032, 2032, 1888, 3968, 0, 0, 0, 0, 0, 0, 0, 0]
def pairs : List (OrdinaryRoute 12 × Vector (Fin 12) 12) := [(⟨[2032, 2032, 1888, 3968, 0, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩, 713⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def rows : List (OrdinaryRoute 12) := pairs.map Prod.fst

theorem target_located : models[713]? = some targetRow := by
  unfold models
  unfold modelSplit00_104
  rw [modelIndexLeft modelSplit00_52Length (i := 713) (by decide)]
  unfold modelSplit00_52
  rw [modelIndexLeft modelSplit00_26Length (i := 713) (by decide)]
  unfold modelSplit00_26
  rw [modelIndexRight modelSplit00_13Length (i := 713) (by decide)]
  unfold modelSplit13_26
  rw [modelIndexRight modelSplit13_19Length (i := 297) (by decide)]
  unfold modelSplit19_26
  rw [modelIndexRight modelSplit19_22Length (i := 105) (by decide)]
  unfold modelSplit22_26
  rw [modelIndexLeft modelSplit22_24Length (i := 9) (by decide)]
  unfold modelSplit22_24
  rw [modelIndexLeft modelLeaf22Length (i := 9) (by decide)]
  decide +kernel

theorem rows_target : ∀ route ∈ rows, route.target = 713 := by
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

end Chunk0743

#print axioms Chunk0720.target_located
#print axioms Chunk0720.route_verified
#print axioms Chunk0721.target_located
#print axioms Chunk0721.route_verified
#print axioms Chunk0722.target_located
#print axioms Chunk0722.route_verified
#print axioms Chunk0723.target_located
#print axioms Chunk0723.route_verified
#print axioms Chunk0724.target_located
#print axioms Chunk0724.route_verified
#print axioms Chunk0725.target_located
#print axioms Chunk0725.route_verified
#print axioms Chunk0726.target_located
#print axioms Chunk0726.route_verified
#print axioms Chunk0727.target_located
#print axioms Chunk0727.route_verified
#print axioms Chunk0728.target_located
#print axioms Chunk0728.route_verified
#print axioms Chunk0729.target_located
#print axioms Chunk0729.route_verified
#print axioms Chunk0730.target_located
#print axioms Chunk0730.route_verified
#print axioms Chunk0731.target_located
#print axioms Chunk0731.route_verified
#print axioms Chunk0732.target_located
#print axioms Chunk0732.route_verified
#print axioms Chunk0733.target_located
#print axioms Chunk0733.route_verified
#print axioms Chunk0734.target_located
#print axioms Chunk0734.route_verified
#print axioms Chunk0735.target_located
#print axioms Chunk0735.route_verified
#print axioms Chunk0736.target_located
#print axioms Chunk0736.route_verified
#print axioms Chunk0737.target_located
#print axioms Chunk0737.route_verified
#print axioms Chunk0738.target_located
#print axioms Chunk0738.route_verified
#print axioms Chunk0739.target_located
#print axioms Chunk0739.route_verified
#print axioms Chunk0740.target_located
#print axioms Chunk0740.route_verified
#print axioms Chunk0741.target_located
#print axioms Chunk0741.route_verified
#print axioms Chunk0742.target_located
#print axioms Chunk0742.route_verified
#print axioms Chunk0743.target_located
#print axioms Chunk0743.route_verified

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.ElevenSevenFirstRoute
