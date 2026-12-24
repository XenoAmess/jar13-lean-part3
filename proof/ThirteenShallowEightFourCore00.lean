module

public import ThirteenShallowEightLowerTargetProofSupport
public import FiniteTopologyLSCategoricalPieces
public import FiniteTopologyLSFirstSubdivisionBeatCover

@[expose] public section

namespace ThirteenShallowEightLowerTargets.FourCores

open FiniteTopology Topology
open ThirteenShallowEightSeven (CycleWitness CocycleRows ordinary_lower_of_cycle_bank)

set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Q000

def coreRows : Rows := [68, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 60, 960]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 9, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 2, 11], [1, 1, 1, 3, 4, 5, 6, 7, 8, 9, 1, 11], [9, 9, 9, 3, 4, 5, 6, 7, 8, 9, 9, 11], [11, 11, 11, 3, 4, 5, 6, 7, 8, 11, 11, 11], [6, 6, 6, 3, 4, 5, 6, 7, 8, 6, 6, 6], [0, 0, 0, 3, 4, 5, 0, 7, 8, 0, 0, 0]]⟩,
  ⟨[1, 3, 8, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 3, 11], [0, 1, 2, 1, 4, 5, 6, 7, 8, 9, 1, 11], [0, 8, 2, 8, 4, 5, 6, 7, 8, 9, 8, 11], [0, 11, 2, 11, 4, 5, 6, 7, 11, 9, 11, 11], [0, 6, 2, 6, 4, 5, 6, 7, 6, 9, 6, 6], [0, 0, 2, 0, 4, 5, 0, 7, 0, 9, 0, 0]]⟩,
  ⟨[1, 4, 7, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 4, 11], [0, 1, 2, 3, 1, 5, 6, 7, 8, 9, 1, 11], [0, 7, 2, 3, 7, 5, 6, 7, 8, 9, 7, 11], [0, 11, 2, 3, 11, 5, 6, 11, 8, 9, 11, 11], [0, 6, 2, 3, 6, 5, 6, 6, 8, 9, 6, 6], [0, 0, 2, 3, 0, 5, 0, 0, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 5, 6, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 5, 11], [6, 1, 2, 3, 4, 1, 6, 7, 8, 9, 1, 11], [6, 6, 2, 3, 4, 6, 6, 7, 8, 9, 6, 11], [11, 11, 2, 3, 4, 11, 11, 7, 8, 9, 11, 11], [6, 6, 2, 3, 4, 6, 6, 7, 8, 9, 6, 6], [0, 0, 2, 3, 4, 0, 0, 7, 8, 9, 0, 0]]⟩]
def tips : Fin 4 → Fin 12 := ![2, 3, 4, 5]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0],10,[2, 1, 3]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0],10,[2, 1, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0],10,[2, 1, 5]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0],10,[3, 1, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0],10,[3, 1, 5]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0],10,[4, 1, 5]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0]]
def entry (i j : Fin 4) : CycleWitness 12 := table[4*i.val+j.val]?.getD ⟨[],0,[]⟩
theorem cocycle_checks : weights.all (fun w => decide (@CocycleRows 12 coreRows w)) = true := by decide +kernel
theorem weights_listed : ∀ i j : Fin 4, i < j → weights.contains (entry i j).weights = true := by decide +kernel
theorem paths_checked : ∀ i j : Fin 4, i < j → (entry i j).PathValid coreOrder (tips i) (tips j) := by decide +kernel
theorem entry_valid : ∀ i j : Fin 4, i < j → (entry i j).Valid coreOrder (tips i) (tips j) := by
  intro i j lt
  exact ⟨of_decide_eq_true (List.all_eq_true.mp cocycle_checks _
    (List.contains_iff_mem.mp (weights_listed i j lt))),paths_checked i j lt⟩

theorem ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder coreOrder)) 4 := by
  refine ⟨checkCategoricalPieces_sound coreOrder (pieces := cover) (by decide +kernel), ?_⟩
  intro c small charts
  have bound := ordinary_lower_of_cycle_bank coreOrder tips entry entry_valid charts
  omega

def faces : Faces := [1, 2, 4, 5, 6, 8, 10, 16, 18, 32, 34, 64, 65, 66, 128, 130, 256, 258, 512, 514, 1024, 1028, 1032, 1040, 1056, 2048, 2112, 2176, 2304, 2560]
def subdivision : Rows := [4104, 697680, 2097176, 0, 0, 4194368, 0, 8388864, 0, 16778240, 0, 67121152, 0, 0, 134250496, 0, 268566528, 0, 537395200, 0, 31457280, 0, 0, 0, 0, 1006632960, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[5, 2176, 66, 2304, 65, 2112, 18, 2560, 1028, 34], [⟨7,8,true⟩, ⟨8,1,false⟩, ⟨9,10,true⟩, ⟨10,1,false⟩, ⟨1,13,true⟩, ⟨13,11,false⟩, ⟨14,27,true⟩, ⟨16,28,true⟩, ⟨18,29,true⟩, ⟨20,21,true⟩, ⟨21,2,false⟩, ⟨2,3,true⟩, ⟨3,0,false⟩, ⟨0,12,true⟩, ⟨12,11,false⟩, ⟨11,26,true⟩, ⟨26,25,false⟩, ⟨27,25,false⟩, ⟨28,25,false⟩, ⟨25,29,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1040, 1032, 10, 258, 1056, 6, 514, 130], [⟨2,4,true⟩, ⟨4,1,false⟩, ⟨7,23,true⟩, ⟨9,24,true⟩, ⟨14,15,true⟩, ⟨15,1,false⟩, ⟨16,17,true⟩, ⟨17,1,false⟩, ⟨18,19,true⟩, ⟨19,1,false⟩, ⟨1,6,true⟩, ⟨6,5,false⟩, ⟨5,22,true⟩, ⟨22,20,false⟩, ⟨23,20,false⟩, ⟨20,24,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 4 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q000

namespace Q001

def coreRows : Rows := [516, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 60, 452]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 2, 11], [11, 11, 11, 3, 4, 5, 6, 7, 8, 9, 11, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 2, 2], [0, 0, 0, 3, 4, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 3, 8, 9, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 8, 1, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 8, 1, 3, 11], [1, 1, 2, 1, 4, 5, 6, 7, 8, 1, 1, 11], [8, 8, 2, 8, 4, 5, 6, 7, 8, 8, 8, 11], [11, 11, 2, 11, 4, 5, 6, 7, 11, 11, 11, 11], [2, 2, 2, 2, 4, 5, 6, 7, 2, 2, 2, 2], [0, 0, 0, 0, 4, 5, 6, 7, 0, 0, 0, 0]]⟩,
  ⟨[1, 4, 7, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 4, 11], [0, 1, 2, 3, 1, 5, 6, 7, 8, 9, 1, 11], [0, 7, 2, 3, 7, 5, 6, 7, 8, 9, 7, 11], [0, 11, 2, 3, 11, 5, 6, 11, 8, 9, 11, 11], [0, 2, 2, 3, 2, 5, 6, 2, 8, 9, 2, 2], [0, 0, 0, 3, 0, 5, 6, 0, 8, 9, 0, 0]]⟩,
  ⟨[1, 5, 6, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 5, 11], [0, 1, 2, 3, 4, 1, 6, 7, 8, 9, 1, 11], [0, 6, 2, 3, 4, 6, 6, 7, 8, 9, 6, 11], [0, 11, 2, 3, 4, 11, 11, 7, 8, 9, 11, 11], [0, 2, 2, 3, 4, 2, 2, 7, 8, 9, 2, 2], [0, 0, 0, 3, 4, 0, 0, 7, 8, 9, 0, 0]]⟩]
def tips : Fin 4 → Fin 12 := ![2, 3, 4, 5]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0],10,[2, 1, 3]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0],10,[2, 1, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0],10,[2, 1, 5]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0],10,[3, 1, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0],10,[3, 1, 5]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0],10,[4, 1, 5]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0]]
def entry (i j : Fin 4) : CycleWitness 12 := table[4*i.val+j.val]?.getD ⟨[],0,[]⟩
theorem cocycle_checks : weights.all (fun w => decide (@CocycleRows 12 coreRows w)) = true := by decide +kernel
theorem weights_listed : ∀ i j : Fin 4, i < j → weights.contains (entry i j).weights = true := by decide +kernel
theorem paths_checked : ∀ i j : Fin 4, i < j → (entry i j).PathValid coreOrder (tips i) (tips j) := by decide +kernel
theorem entry_valid : ∀ i j : Fin 4, i < j → (entry i j).Valid coreOrder (tips i) (tips j) := by
  intro i j lt
  exact ⟨of_decide_eq_true (List.all_eq_true.mp cocycle_checks _
    (List.contains_iff_mem.mp (weights_listed i j lt))),paths_checked i j lt⟩

theorem ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder coreOrder)) 4 := by
  refine ⟨checkCategoricalPieces_sound coreOrder (pieces := cover) (by decide +kernel), ?_⟩
  intro c small charts
  have bound := ordinary_lower_of_cycle_bank coreOrder tips entry entry_valid charts
  omega

def faces : Faces := [1, 2, 4, 5, 6, 8, 10, 16, 18, 32, 34, 64, 66, 128, 130, 256, 258, 512, 513, 514, 1024, 1028, 1032, 1040, 1056, 2048, 2052, 2112, 2176, 2304]
def subdivision : Rows := [262152, 611664, 69206040, 0, 0, 4194368, 0, 8388864, 0, 16778240, 0, 134221824, 0, 268451840, 0, 536936448, 0, 786432, 0, 0, 31457280, 0, 0, 0, 0, 1006632960, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[5, 2112, 130, 2176, 2052, 18, 2304, 1028, 34], [⟨0,3,true⟩, ⟨3,2,false⟩, ⟨7,8,true⟩, ⟨8,1,false⟩, ⟨9,10,true⟩, ⟨10,1,false⟩, ⟨1,14,true⟩, ⟨11,27,true⟩, ⟨14,13,false⟩, ⟨13,28,true⟩, ⟨15,29,true⟩, ⟨20,21,true⟩, ⟨21,2,false⟩, ⟨2,26,true⟩, ⟨26,25,false⟩, ⟨27,25,false⟩, ⟨28,25,false⟩, ⟨25,29,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1040, 1032, 10, 513, 66, 1056, 6, 514, 258], [⟨0,18,true⟩, ⟨2,4,true⟩, ⟨4,1,false⟩, ⟨7,23,true⟩, ⟨9,24,true⟩, ⟨11,12,true⟩, ⟨12,1,false⟩, ⟨15,16,true⟩, ⟨16,1,false⟩, ⟨18,17,false⟩, ⟨17,19,true⟩, ⟨19,1,false⟩, ⟨1,6,true⟩, ⟨6,5,false⟩, ⟨5,22,true⟩, ⟨22,20,false⟩, ⟨23,20,false⟩, ⟨20,24,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 4 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q001

namespace Q002

def coreRows : Rows := [520, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 60, 452]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 9, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 8, 1, 10, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 2, 10, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 2, 2, 11], [11, 11, 11, 3, 4, 5, 6, 7, 8, 11, 11, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 2, 2, 2], [1, 1, 1, 3, 4, 5, 6, 7, 8, 1, 1, 1], [3, 3, 3, 3, 4, 5, 6, 7, 8, 3, 3, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 0, 0, 0]]⟩,
  ⟨[0, 1, 3, 8, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 3, 11], [1, 1, 2, 1, 4, 5, 6, 7, 8, 9, 1, 11], [8, 8, 2, 8, 4, 5, 6, 7, 8, 9, 8, 11], [11, 11, 2, 11, 4, 5, 6, 7, 11, 9, 11, 11], [2, 2, 2, 2, 4, 5, 6, 7, 2, 9, 2, 2], [1, 1, 1, 1, 4, 5, 6, 7, 1, 9, 1, 1], [3, 3, 3, 3, 4, 5, 6, 7, 3, 9, 3, 3], [0, 0, 0, 0, 4, 5, 6, 7, 0, 9, 0, 0]]⟩,
  ⟨[1, 4, 7, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 4, 11], [0, 1, 2, 3, 1, 5, 6, 7, 8, 9, 1, 11], [0, 7, 2, 3, 7, 5, 6, 7, 8, 9, 7, 11], [0, 11, 2, 3, 11, 5, 6, 11, 8, 9, 11, 11], [0, 2, 2, 3, 2, 5, 6, 2, 8, 9, 2, 2], [0, 1, 1, 3, 1, 5, 6, 1, 8, 9, 1, 1], [0, 3, 3, 3, 3, 5, 6, 3, 8, 9, 3, 3], [0, 0, 0, 0, 0, 5, 6, 0, 8, 9, 0, 0]]⟩,
  ⟨[1, 5, 6, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 5, 11], [0, 1, 2, 3, 4, 1, 6, 7, 8, 9, 1, 11], [0, 6, 2, 3, 4, 6, 6, 7, 8, 9, 6, 11], [0, 11, 2, 3, 4, 11, 11, 7, 8, 9, 11, 11], [0, 2, 2, 3, 4, 2, 2, 7, 8, 9, 2, 2], [0, 1, 1, 3, 4, 1, 1, 7, 8, 9, 1, 1], [0, 3, 3, 3, 4, 3, 3, 7, 8, 9, 3, 3], [0, 0, 0, 0, 4, 0, 0, 7, 8, 9, 0, 0]]⟩]
def tips : Fin 4 → Fin 12 := ![2, 3, 4, 5]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0],10,[2, 1, 3]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0],10,[2, 1, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0],10,[2, 1, 5]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0],10,[3, 1, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0],10,[3, 1, 5]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0],10,[4, 1, 5]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0]]
def entry (i j : Fin 4) : CycleWitness 12 := table[4*i.val+j.val]?.getD ⟨[],0,[]⟩
theorem cocycle_checks : weights.all (fun w => decide (@CocycleRows 12 coreRows w)) = true := by decide +kernel
theorem weights_listed : ∀ i j : Fin 4, i < j → weights.contains (entry i j).weights = true := by decide +kernel
theorem paths_checked : ∀ i j : Fin 4, i < j → (entry i j).PathValid coreOrder (tips i) (tips j) := by decide +kernel
theorem entry_valid : ∀ i j : Fin 4, i < j → (entry i j).Valid coreOrder (tips i) (tips j) := by
  intro i j lt
  exact ⟨of_decide_eq_true (List.all_eq_true.mp cocycle_checks _
    (List.contains_iff_mem.mp (weights_listed i j lt))),paths_checked i j lt⟩

theorem ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder coreOrder)) 4 := by
  refine ⟨checkCategoricalPieces_sound coreOrder (pieces := cover) (by decide +kernel), ?_⟩
  intro c small charts
  have bound := ordinary_lower_of_cycle_bank coreOrder tips entry entry_valid charts
  omega

def faces : Faces := [1, 2, 4, 6, 8, 9, 10, 16, 18, 32, 34, 64, 66, 128, 130, 256, 258, 512, 513, 514, 1024, 1028, 1032, 1040, 1056, 2048, 2052, 2112, 2176, 2304]
def subdivision : Rows := [262176, 611656, 69206024, 0, 4194400, 0, 0, 8388864, 0, 16778240, 0, 134221824, 0, 268451840, 0, 536936448, 0, 786432, 0, 0, 31457280, 0, 0, 0, 0, 1006632960, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[6, 2112, 130, 2176, 18, 2304, 1028, 9, 34, 10], [⟨0,5,true⟩, ⟨5,4,false⟩, ⟨4,6,true⟩, ⟨6,1,false⟩, ⟨7,8,true⟩, ⟨8,1,false⟩, ⟨9,10,true⟩, ⟨10,1,false⟩, ⟨11,27,true⟩, ⟨15,29,true⟩, ⟨20,21,true⟩, ⟨21,2,false⟩, ⟨2,3,true⟩, ⟨3,1,false⟩, ⟨1,14,true⟩, ⟨14,13,false⟩, ⟨13,28,true⟩, ⟨27,25,false⟩, ⟨28,25,false⟩, ⟨25,29,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1040, 1032, 10, 513, 66, 2052, 1056, 514, 258, 6], [⟨0,18,true⟩, ⟨7,23,true⟩, ⟨9,24,true⟩, ⟨11,12,true⟩, ⟨12,1,false⟩, ⟨15,16,true⟩, ⟨16,1,false⟩, ⟨18,17,false⟩, ⟨17,19,true⟩, ⟨19,1,false⟩, ⟨23,20,false⟩, ⟨24,20,false⟩, ⟨20,22,true⟩, ⟨22,4,false⟩, ⟨4,6,true⟩, ⟨6,1,false⟩, ⟨1,3,true⟩, ⟨3,2,false⟩, ⟨2,26,true⟩, ⟨25,26,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 4 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q002

namespace Q003

def coreRows : Rows := [548, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 480]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 8, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 2, 11], [1, 1, 1, 3, 4, 5, 6, 7, 8, 9, 1, 11], [8, 8, 8, 3, 4, 5, 6, 7, 8, 9, 8, 11], [11, 11, 11, 3, 4, 5, 6, 7, 11, 9, 11, 11], [5, 5, 5, 3, 4, 5, 6, 7, 5, 9, 5, 5], [0, 0, 0, 3, 4, 0, 6, 7, 0, 9, 0, 0]]⟩,
  ⟨[0, 1, 3, 7, 9, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 8, 1, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 8, 1, 3, 11], [1, 1, 2, 1, 4, 5, 6, 7, 8, 1, 1, 11], [7, 7, 2, 7, 4, 5, 6, 7, 8, 7, 7, 11], [11, 11, 2, 11, 4, 5, 6, 11, 8, 11, 11, 11], [5, 5, 2, 5, 4, 5, 6, 5, 8, 5, 5, 5], [0, 0, 2, 0, 4, 0, 6, 0, 8, 0, 0, 0]]⟩,
  ⟨[1, 4, 6, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 4, 11], [0, 1, 2, 3, 1, 5, 6, 7, 8, 9, 1, 11], [0, 6, 2, 3, 6, 5, 6, 7, 8, 9, 6, 11], [0, 11, 2, 3, 11, 5, 11, 7, 8, 9, 11, 11], [0, 5, 2, 3, 5, 5, 5, 7, 8, 9, 5, 5], [0, 0, 2, 3, 0, 0, 0, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 5, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 4, 11, 6, 7, 8, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 5], [0, 0, 2, 3, 4, 0, 6, 7, 8, 9, 10, 0]]⟩]
def tips : Fin 4 → Fin 12 := ![5, 6, 7, 8]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[5, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 1, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[5, 1, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 1, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[6, 1, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 1, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256]]
def entry (i j : Fin 4) : CycleWitness 12 := table[4*i.val+j.val]?.getD ⟨[],0,[]⟩
theorem cocycle_checks : weights.all (fun w => decide (@CocycleRows 12 coreRows w)) = true := by decide +kernel
theorem weights_listed : ∀ i j : Fin 4, i < j → weights.contains (entry i j).weights = true := by decide +kernel
theorem paths_checked : ∀ i j : Fin 4, i < j → (entry i j).PathValid coreOrder (tips i) (tips j) := by decide +kernel
theorem entry_valid : ∀ i j : Fin 4, i < j → (entry i j).Valid coreOrder (tips i) (tips j) := by
  intro i j lt
  exact ⟨of_decide_eq_true (List.all_eq_true.mp cocycle_checks _
    (List.contains_iff_mem.mp (weights_listed i j lt))),paths_checked i j lt⟩

theorem ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder coreOrder)) 4 := by
  refine ⟨checkCategoricalPieces_sound coreOrder (pieces := cover) (by decide +kernel), ?_⟩
  intro c small charts
  have bound := ordinary_lower_of_cycle_bank coreOrder tips entry entry_valid charts
  omega

def faces : Faces := [1, 2, 4, 5, 6, 8, 10, 16, 18, 32, 33, 34, 64, 66, 128, 130, 256, 258, 512, 513, 514, 1024, 1028, 1032, 1040, 2048, 2080, 2112, 2176, 2304]
def subdivision : Rows := [525320, 1222992, 4194328, 0, 0, 8388672, 0, 16777472, 0, 67111936, 0, 0, 134225920, 0, 268468224, 0, 537001984, 0, 1572864, 0, 0, 29360128, 0, 0, 0, 1006632960, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[5, 2112, 66, 2176, 34, 18, 2304, 514, 6], [⟨0,3,true⟩, ⟨3,2,false⟩, ⟨2,4,true⟩, ⟨4,1,false⟩, ⟨7,8,true⟩, ⟨8,1,false⟩, ⟨9,11,true⟩, ⟨11,1,false⟩, ⟨14,28,true⟩, ⟨16,29,true⟩, ⟨18,20,true⟩, ⟨20,1,false⟩, ⟨1,13,true⟩, ⟨13,12,false⟩, ⟨12,27,true⟩, ⟨27,25,false⟩, ⟨28,25,false⟩, ⟨25,29,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1032, 1028, 10, 258, 2080, 1040, 513, 130, 33, 5], [⟨7,24,true⟩, ⟨14,15,true⟩, ⟨15,1,false⟩, ⟨16,17,true⟩, ⟨17,1,false⟩, ⟨1,6,true⟩, ⟨6,5,false⟩, ⟨5,23,true⟩, ⟨18,19,true⟩, ⟨19,0,false⟩, ⟨23,21,false⟩, ⟨24,21,false⟩, ⟨21,22,true⟩, ⟨22,2,false⟩, ⟨2,3,true⟩, ⟨3,0,false⟩, ⟨0,10,true⟩, ⟨10,9,false⟩, ⟨9,26,true⟩, ⟨25,26,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 4 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q003

end ThirteenShallowEightLowerTargets.FourCores
