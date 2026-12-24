module

public import ThirteenShallowEightLowerTargetProofSupport
public import FiniteTopologyLSCategoricalPieces
public import FiniteTopologyLSFirstSubdivisionBeatCover

@[expose] public section

namespace ThirteenShallowEightLowerTargets.LowerCores

open FiniteTopology Topology
open ThirteenShallowEightSeven (CycleWitness CocycleRows ordinary_lower_of_cycle_bank)

set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Q000

def coreRows : Rows := [36, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 9, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 2, 11], [1, 1, 1, 3, 4, 5, 6, 7, 8, 9, 1, 11], [9, 9, 9, 3, 4, 5, 6, 7, 8, 9, 9, 11], [11, 11, 11, 3, 4, 5, 6, 7, 8, 11, 11, 11], [5, 5, 5, 3, 4, 5, 6, 7, 8, 5, 5, 5], [0, 0, 0, 3, 4, 0, 6, 7, 8, 0, 0, 0]]⟩,
  ⟨[1, 3, 8, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 3, 11], [0, 1, 2, 1, 4, 5, 6, 7, 8, 9, 1, 11], [0, 8, 2, 8, 4, 5, 6, 7, 8, 9, 8, 11], [0, 11, 2, 11, 4, 5, 6, 7, 11, 9, 11, 11], [0, 5, 2, 5, 4, 5, 6, 7, 5, 9, 5, 5], [0, 0, 2, 0, 4, 0, 6, 7, 0, 9, 0, 0]]⟩,
  ⟨[1, 4, 7, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 4, 11], [0, 1, 2, 3, 1, 5, 6, 7, 8, 9, 1, 11], [0, 7, 2, 3, 7, 5, 6, 7, 8, 9, 7, 11], [0, 11, 2, 3, 11, 5, 6, 11, 8, 9, 11, 11], [0, 5, 2, 3, 5, 5, 6, 5, 8, 9, 5, 5], [0, 0, 2, 3, 0, 0, 6, 0, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 5, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 4, 11, 6, 7, 8, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 5], [0, 0, 2, 3, 4, 0, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[1, 6, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 11, 2, 3, 4, 5, 11, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 5, 7, 8, 9, 10, 5], [0, 0, 2, 3, 4, 0, 0, 7, 8, 9, 10, 0]]⟩]
def tips : Fin 5 → Fin 12 := ![5, 6, 7, 8, 9]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[5, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 1, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[5, 1, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[5, 1, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 1, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[6, 1, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[6, 1, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 1, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[7, 1, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[8, 1, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512]]
def entry (i j : Fin 5) : CycleWitness 12 := table[5*i.val+j.val]?.getD ⟨[],0,[]⟩
theorem cocycle_checks : weights.all (fun w => decide (@CocycleRows 12 coreRows w)) = true := by decide +kernel
theorem weights_listed : ∀ i j : Fin 5, i < j → weights.contains (entry i j).weights = true := by decide +kernel
theorem paths_checked : ∀ i j : Fin 5, i < j → (entry i j).PathValid coreOrder (tips i) (tips j) := by decide +kernel
theorem entry_valid : ∀ i j : Fin 5, i < j → (entry i j).Valid coreOrder (tips i) (tips j) := by
  intro i j lt
  exact ⟨of_decide_eq_true (List.all_eq_true.mp cocycle_checks _
    (List.contains_iff_mem.mp (weights_listed i j lt))),paths_checked i j lt⟩

theorem ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder coreOrder)) 5 := by
  refine ⟨checkCategoricalPieces_sound coreOrder (pieces := cover) (by decide +kernel), ?_⟩
  intro c small charts
  have bound := ordinary_lower_of_cycle_bank coreOrder tips entry entry_valid charts
  omega

def faces : Faces := [1, 2, 4, 5, 6, 8, 10, 16, 18, 32, 33, 34, 64, 66, 128, 130, 256, 258, 512, 514, 1024, 1028, 1032, 1040, 2048, 2080, 2112, 2176, 2304, 2560]
def subdivision : Rows := [1032, 698704, 2097176, 0, 0, 4194368, 0, 8388864, 0, 33557504, 0, 0, 67117056, 0, 134250496, 0, 268566528, 0, 537395200, 0, 14680064, 0, 0, 0, 1040187392, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[5, 2176, 66, 2304, 34, 2112, 18, 2560, 1028, 6], [⟨0,3,true⟩, ⟨3,2,false⟩, ⟨7,8,true⟩, ⟨8,1,false⟩, ⟨9,11,true⟩, ⟨11,1,false⟩, ⟨14,27,true⟩, ⟨16,28,true⟩, ⟨18,29,true⟩, ⟨20,21,true⟩, ⟨21,2,false⟩, ⟨2,4,true⟩, ⟨4,1,false⟩, ⟨1,13,true⟩, ⟨13,12,false⟩, ⟨12,26,true⟩, ⟨26,24,false⟩, ⟨27,24,false⟩, ⟨28,24,false⟩, ⟨24,29,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1040, 1032, 10, 258, 2080, 514, 130, 33, 5, 6], [⟨7,23,true⟩, ⟨14,15,true⟩, ⟨15,1,false⟩, ⟨16,17,true⟩, ⟨17,1,false⟩, ⟨18,19,true⟩, ⟨19,1,false⟩, ⟨23,20,false⟩, ⟨20,22,true⟩, ⟨22,5,false⟩, ⟨5,6,true⟩, ⟨6,1,false⟩, ⟨1,4,true⟩, ⟨4,2,false⟩, ⟨2,3,true⟩, ⟨3,0,false⟩, ⟨0,10,true⟩, ⟨10,9,false⟩, ⟨9,25,true⟩, ⟨24,25,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q000

namespace Q001

def coreRows : Rows := [120, 1984, 2040, 0, 0, 0, 0, 0, 0, 0, 0]
theorem coreOrder : StrictOrder 11 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 10, 2, 2, 4, 5, 6, 7, 8, 9, 10], [10, 10, 10, 10, 4, 5, 6, 7, 8, 9, 10], [1, 1, 1, 1, 4, 5, 6, 7, 8, 9, 1], [6, 6, 6, 6, 4, 5, 6, 7, 8, 9, 6], [0, 0, 0, 0, 4, 5, 0, 7, 8, 9, 0]]⟩,
  ⟨[0, 1, 2, 4, 9],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 9, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 9, 2, 3, 2, 5, 6, 7, 8, 9, 10], [9, 9, 9, 3, 9, 5, 6, 7, 8, 9, 10], [1, 1, 1, 3, 1, 5, 6, 7, 8, 1, 10], [6, 6, 6, 3, 6, 5, 6, 7, 8, 6, 10], [0, 0, 0, 3, 0, 5, 0, 7, 8, 0, 10]]⟩,
  ⟨[0, 1, 2, 5, 8],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 8, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 8, 2, 3, 4, 2, 6, 7, 8, 9, 10], [8, 8, 8, 3, 4, 8, 6, 7, 8, 9, 10], [1, 1, 1, 3, 4, 1, 6, 7, 1, 9, 10], [6, 6, 6, 3, 4, 6, 6, 7, 6, 9, 10], [0, 0, 0, 3, 4, 0, 0, 7, 0, 9, 10]]⟩,
  ⟨[0, 1, 2, 6],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 6, 6, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 3, 4, 5, 0, 7, 8, 9, 10]]⟩,
  ⟨[1, 2, 7],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 7, 7, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 1, 3, 4, 5, 6, 1, 8, 9, 10], [0, 6, 6, 3, 4, 5, 6, 6, 8, 9, 10], [0, 0, 0, 3, 4, 5, 0, 0, 8, 9, 10]]⟩]
def tips : Fin 5 → Fin 11 := ![6, 7, 8, 9, 10]
def table : List (CycleWitness 11) := [⟨[],0,[]⟩, ⟨[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0],2,[6, 1, 7]⟩, ⟨[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],2,[6, 1, 8]⟩, ⟨[0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0],2,[6, 1, 9]⟩, ⟨[0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0],2,[6, 1, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],2,[7, 1, 8]⟩, ⟨[0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0],2,[7, 1, 9]⟩, ⟨[0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0],2,[7, 1, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0],2,[8, 1, 9]⟩, ⟨[0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0],2,[8, 1, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0],2,[9, 1, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0]]
def entry (i j : Fin 5) : CycleWitness 11 := table[5*i.val+j.val]?.getD ⟨[],0,[]⟩
theorem cocycle_checks : weights.all (fun w => decide (@CocycleRows 11 coreRows w)) = true := by decide +kernel
theorem weights_listed : ∀ i j : Fin 5, i < j → weights.contains (entry i j).weights = true := by decide +kernel
theorem paths_checked : ∀ i j : Fin 5, i < j → (entry i j).PathValid coreOrder (tips i) (tips j) := by decide +kernel
theorem entry_valid : ∀ i j : Fin 5, i < j → (entry i j).Valid coreOrder (tips i) (tips j) := by
  intro i j lt
  exact ⟨of_decide_eq_true (List.all_eq_true.mp cocycle_checks _
    (List.contains_iff_mem.mp (weights_listed i j lt))),paths_checked i j lt⟩

theorem ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder coreOrder)) 5 := by
  refine ⟨checkCategoricalPieces_sound coreOrder (pieces := cover) (by decide +kernel), ?_⟩
  intro c small charts
  have bound := ordinary_lower_of_cycle_bank coreOrder tips entry entry_valid charts
  omega

def faces : Faces := [1, 2, 4, 8, 9, 12, 16, 17, 20, 32, 33, 36, 64, 65, 66, 68, 128, 130, 132, 256, 258, 260, 512, 514, 516, 1024, 1026, 1028]
def subdivision : Rows := [9360, 76693504, 153389344, 48, 0, 0, 384, 0, 0, 3072, 0, 0, 57344, 0, 0, 0, 393216, 0, 0, 3145728, 0, 0, 25165824, 0, 0, 201326592, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[132, 17, 33, 514, 258, 68, 20, 130, 1028], [⟨9,10,true⟩, ⟨10,0,false⟩, ⟨0,7,true⟩, ⟨7,6,false⟩, ⟨6,8,true⟩, ⟨8,2,false⟩, ⟨12,15,true⟩, ⟨15,2,false⟩, ⟨19,20,true⟩, ⟨20,1,false⟩, ⟨22,23,true⟩, ⟨23,1,false⟩, ⟨1,17,true⟩, ⟨17,16,false⟩, ⟨16,18,true⟩, ⟨18,2,false⟩, ⟨2,27,true⟩, ⟨25,27,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1026, 12, 36, 260, 9, 66, 516, 65], [⟨9,11,true⟩, ⟨11,2,false⟩, ⟨19,21,true⟩, ⟨21,2,false⟩, ⟨22,24,true⟩, ⟨24,2,false⟩, ⟨2,5,true⟩, ⟨5,3,false⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨0,13,true⟩, ⟨13,12,false⟩, ⟨12,14,true⟩, ⟨14,1,false⟩, ⟨1,26,true⟩, ⟨25,26,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q001

namespace Q002

def coreRows : Rows := [248, 1920, 2040, 0, 0, 0, 0, 0, 0, 0, 0]
theorem coreOrder : StrictOrder 11 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 10, 2, 2, 4, 5, 6, 7, 8, 9, 10], [10, 10, 10, 10, 4, 5, 6, 7, 8, 9, 10], [1, 1, 1, 1, 4, 5, 6, 7, 8, 9, 1], [7, 7, 7, 7, 4, 5, 6, 7, 8, 9, 7], [0, 0, 0, 0, 4, 5, 6, 0, 8, 9, 0]]⟩,
  ⟨[0, 1, 2, 4, 9],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 9, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 9, 2, 3, 2, 5, 6, 7, 8, 9, 10], [9, 9, 9, 3, 9, 5, 6, 7, 8, 9, 10], [1, 1, 1, 3, 1, 5, 6, 7, 8, 1, 10], [7, 7, 7, 3, 7, 5, 6, 7, 8, 7, 10], [0, 0, 0, 3, 0, 5, 6, 0, 8, 0, 10]]⟩,
  ⟨[0, 1, 2, 5, 8],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 8, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 8, 2, 3, 4, 2, 6, 7, 8, 9, 10], [8, 8, 8, 3, 4, 8, 6, 7, 8, 9, 10], [1, 1, 1, 3, 4, 1, 6, 7, 1, 9, 10], [7, 7, 7, 3, 4, 7, 6, 7, 7, 9, 10], [0, 0, 0, 3, 4, 0, 6, 0, 0, 9, 10]]⟩,
  ⟨[0, 2, 6],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 1, 6, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 0, 3, 4, 5, 0, 7, 8, 9, 10]]⟩,
  ⟨[0, 1, 2, 7],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 7, 7, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 3, 4, 5, 6, 0, 8, 9, 10]]⟩]
def tips : Fin 5 → Fin 11 := ![3, 4, 5, 6, 7]
def table : List (CycleWitness 11) := [⟨[],0,[]⟩, ⟨[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 4]⟩, ⟨[0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 5]⟩, ⟨[0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 6]⟩, ⟨[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 5]⟩, ⟨[0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 6]⟩, ⟨[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 0, 6]⟩, ⟨[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 0, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0],2,[6, 0, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0]]
def entry (i j : Fin 5) : CycleWitness 11 := table[5*i.val+j.val]?.getD ⟨[],0,[]⟩
theorem cocycle_checks : weights.all (fun w => decide (@CocycleRows 11 coreRows w)) = true := by decide +kernel
theorem weights_listed : ∀ i j : Fin 5, i < j → weights.contains (entry i j).weights = true := by decide +kernel
theorem paths_checked : ∀ i j : Fin 5, i < j → (entry i j).PathValid coreOrder (tips i) (tips j) := by decide +kernel
theorem entry_valid : ∀ i j : Fin 5, i < j → (entry i j).Valid coreOrder (tips i) (tips j) := by
  intro i j lt
  exact ⟨of_decide_eq_true (List.all_eq_true.mp cocycle_checks _
    (List.contains_iff_mem.mp (weights_listed i j lt))),paths_checked i j lt⟩

theorem ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder coreOrder)) 5 := by
  refine ⟨checkCategoricalPieces_sound coreOrder (pieces := cover) (by decide +kernel), ?_⟩
  intro c small charts
  have bound := ordinary_lower_of_cycle_bank coreOrder tips entry entry_valid charts
  omega

def faces : Faces := [1, 2, 4, 8, 9, 12, 16, 17, 20, 32, 33, 36, 64, 65, 68, 128, 129, 130, 132, 256, 258, 260, 512, 514, 516, 1024, 1026, 1028]
def subdivision : Rows := [74896, 76677120, 153372960, 48, 0, 0, 384, 0, 0, 3072, 0, 0, 24576, 0, 0, 458752, 0, 0, 0, 3145728, 0, 0, 25165824, 0, 0, 201326592, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[9, 130, 65, 1026, 36, 514, 132, 12], [⟨9,11,true⟩, ⟨11,2,false⟩, ⟨12,13,true⟩, ⟨13,0,false⟩, ⟨0,4,true⟩, ⟨4,3,false⟩, ⟨3,5,true⟩, ⟨5,2,false⟩, ⟨2,18,true⟩, ⟨18,15,false⟩, ⟨15,17,true⟩, ⟨17,1,false⟩, ⟨22,23,true⟩, ⟨23,1,false⟩, ⟨1,26,true⟩, ⟨25,26,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[258, 260, 17, 129, 20, 516, 1028, 68, 33], [⟨1,20,true⟩, ⟨9,10,true⟩, ⟨10,0,false⟩, ⟨12,14,true⟩, ⟨14,2,false⟩, ⟨15,16,true⟩, ⟨16,0,false⟩, ⟨0,7,true⟩, ⟨7,6,false⟩, ⟨6,8,true⟩, ⟨8,2,false⟩, ⟨20,19,false⟩, ⟨19,21,true⟩, ⟨21,2,false⟩, ⟨22,24,true⟩, ⟨24,2,false⟩, ⟨2,27,true⟩, ⟨25,27,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q002

namespace Q003

def coreRows : Rows := [248, 1984, 2040, 0, 0, 0, 0, 0, 0, 0, 0]
theorem coreOrder : StrictOrder 11 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 10, 2, 2, 4, 5, 6, 7, 8, 9, 10], [10, 10, 10, 10, 4, 5, 6, 7, 8, 9, 10], [1, 1, 1, 1, 4, 5, 6, 7, 8, 9, 1], [6, 6, 6, 6, 4, 5, 6, 7, 8, 9, 6], [0, 0, 0, 0, 4, 5, 0, 7, 8, 9, 0]]⟩,
  ⟨[0, 1, 2, 4, 9],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 9, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 9, 2, 3, 2, 5, 6, 7, 8, 9, 10], [9, 9, 9, 3, 9, 5, 6, 7, 8, 9, 10], [1, 1, 1, 3, 1, 5, 6, 7, 8, 1, 10], [6, 6, 6, 3, 6, 5, 6, 7, 8, 6, 10], [0, 0, 0, 3, 0, 5, 0, 7, 8, 0, 10]]⟩,
  ⟨[0, 1, 2, 5, 8],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 8, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 8, 2, 3, 4, 2, 6, 7, 8, 9, 10], [8, 8, 8, 3, 4, 8, 6, 7, 8, 9, 10], [1, 1, 1, 3, 4, 1, 6, 7, 1, 9, 10], [6, 6, 6, 3, 4, 6, 6, 7, 6, 9, 10], [0, 0, 0, 3, 4, 0, 0, 7, 0, 9, 10]]⟩,
  ⟨[0, 1, 2, 6],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 6, 6, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 3, 4, 5, 0, 7, 8, 9, 10]]⟩,
  ⟨[0, 1, 2, 7],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 7, 7, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 3, 4, 5, 6, 0, 8, 9, 10]]⟩]
def tips : Fin 5 → Fin 11 := ![3, 4, 5, 6, 7]
def table : List (CycleWitness 11) := [⟨[],0,[]⟩, ⟨[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 4]⟩, ⟨[0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 5]⟩, ⟨[0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 6]⟩, ⟨[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 5]⟩, ⟨[0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 6]⟩, ⟨[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 0, 6]⟩, ⟨[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 0, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[6, 0, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0], [0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def entry (i j : Fin 5) : CycleWitness 11 := table[5*i.val+j.val]?.getD ⟨[],0,[]⟩
theorem cocycle_checks : weights.all (fun w => decide (@CocycleRows 11 coreRows w)) = true := by decide +kernel
theorem weights_listed : ∀ i j : Fin 5, i < j → weights.contains (entry i j).weights = true := by decide +kernel
theorem paths_checked : ∀ i j : Fin 5, i < j → (entry i j).PathValid coreOrder (tips i) (tips j) := by decide +kernel
theorem entry_valid : ∀ i j : Fin 5, i < j → (entry i j).Valid coreOrder (tips i) (tips j) := by
  intro i j lt
  exact ⟨of_decide_eq_true (List.all_eq_true.mp cocycle_checks _
    (List.contains_iff_mem.mp (weights_listed i j lt))),paths_checked i j lt⟩

theorem ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder coreOrder)) 5 := by
  refine ⟨checkCategoricalPieces_sound coreOrder (pieces := cover) (by decide +kernel), ?_⟩
  intro c small charts
  have bound := ordinary_lower_of_cycle_bank coreOrder tips entry entry_valid charts
  omega

def faces : Faces := [1, 2, 4, 8, 9, 12, 16, 17, 20, 32, 33, 36, 64, 65, 66, 68, 128, 129, 130, 132, 256, 258, 260, 512, 514, 516, 1024, 1026, 1028]
def subdivision : Rows := [140432, 153370624, 306743584, 48, 0, 0, 384, 0, 0, 3072, 0, 0, 57344, 0, 0, 0, 917504, 0, 0, 0, 6291456, 0, 0, 50331648, 0, 0, 402653184, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[17, 1028, 132, 130, 9, 66, 65, 260], [⟨3,4,true⟩, ⟨4,0,false⟩, ⟨6,7,true⟩, ⟨7,0,false⟩, ⟨0,13,true⟩, ⟨13,12,false⟩, ⟨12,14,true⟩, ⟨14,1,false⟩, ⟨1,18,true⟩, ⟨18,16,false⟩, ⟨16,19,true⟩, ⟨19,2,false⟩, ⟨20,22,true⟩, ⟨22,2,false⟩, ⟨2,28,true⟩, ⟨26,28,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[514, 36, 12, 33, 516, 258, 68, 20, 129, 1026], [⟨3,5,true⟩, ⟨5,2,false⟩, ⟨6,8,true⟩, ⟨8,2,false⟩, ⟨12,15,true⟩, ⟨15,2,false⟩, ⟨16,17,true⟩, ⟨17,0,false⟩, ⟨0,10,true⟩, ⟨10,9,false⟩, ⟨9,11,true⟩, ⟨11,2,false⟩, ⟨2,25,true⟩, ⟨20,21,true⟩, ⟨21,1,false⟩, ⟨25,23,false⟩, ⟨23,24,true⟩, ⟨24,1,false⟩, ⟨1,27,true⟩, ⟨26,27,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q003

end ThirteenShallowEightLowerTargets.LowerCores
