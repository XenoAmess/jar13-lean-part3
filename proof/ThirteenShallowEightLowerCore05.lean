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

namespace Q020

def coreRows : Rows := [2040, 1248, 120, 0, 0, 0, 0, 0, 0, 0, 0, 920]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 3, 3, 4, 5, 6, 7, 8, 9, 0, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 3, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 11, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 3, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 2, 4, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 1, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 11, 3, 11, 5, 6, 7, 8, 9, 10, 11], [3, 1, 3, 3, 3, 5, 6, 7, 8, 9, 10, 3], [0, 1, 0, 0, 0, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 5, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 10, 11], [9, 9, 9, 3, 4, 9, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 11, 6, 7, 8, 11, 10, 11], [3, 3, 3, 3, 4, 3, 6, 7, 8, 3, 10, 3], [0, 0, 0, 0, 4, 0, 6, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 1, 2, 6, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 6, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 5, 0, 7, 8, 9, 10, 11], [8, 8, 8, 3, 4, 5, 8, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 5, 11, 7, 11, 9, 10, 11], [3, 3, 3, 3, 4, 5, 3, 7, 3, 9, 10, 3], [0, 0, 0, 0, 4, 5, 0, 7, 0, 9, 10, 0]]⟩,
  ⟨[0, 1, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [3, 3, 2, 3, 4, 5, 6, 3, 8, 9, 10, 3], [0, 0, 2, 0, 4, 5, 6, 0, 8, 9, 10, 0]]⟩]
def tips : Fin 5 → Fin 12 := ![3, 4, 5, 6, 7]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 4]⟩, ⟨[0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 5]⟩, ⟨[0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[3, 0, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 5]⟩, ⟨[0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[4, 0, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[5, 0, 6]⟩, ⟨[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[5, 0, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[6, 0, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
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

def faces : Faces := [1, 2, 4, 8, 9, 12, 16, 17, 20, 32, 33, 34, 36, 64, 65, 66, 68, 128, 129, 130, 256, 257, 512, 513, 1024, 1025, 1026, 2048, 2056, 2064, 2176, 2304, 2560]
def subdivision : Rows := [44319888, 67667968, 69920, 268435504, 0, 0, 536871296, 0, 0, 7168, 0, 0, 0, 114688, 0, 0, 0, 1074528256, 0, 0, 2149580800, 0, 4303355904, 0, 100663296, 0, 0, 8321499136, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[2304, 33, 2056, 513, 1025, 2560, 34, 129, 65, 20, 68], [⟨1,11,true⟩, ⟨3,28,true⟩, ⟨6,8,true⟩, ⟨8,2,false⟩, ⟨2,16,true⟩, ⟨11,9,false⟩, ⟨9,10,true⟩, ⟨10,0,false⟩, ⟨16,13,false⟩, ⟨13,14,true⟩, ⟨14,0,false⟩, ⟨17,18,true⟩, ⟨18,0,false⟩, ⟨20,31,true⟩, ⟨24,25,true⟩, ⟨25,0,false⟩, ⟨0,23,true⟩, ⟨23,22,false⟩, ⟨22,32,true⟩, ⟨28,27,false⟩, ⟨31,27,false⟩, ⟨27,32,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[36, 1026, 2064, 257, 9, 2176, 66, 130, 12, 17], [⟨9,12,true⟩, ⟨12,2,false⟩, ⟨2,5,true⟩, ⟨5,3,false⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨13,15,true⟩, ⟨15,1,false⟩, ⟨20,21,true⟩, ⟨21,0,false⟩, ⟨0,7,true⟩, ⟨7,6,false⟩, ⟨6,29,true⟩, ⟨24,26,true⟩, ⟨26,1,false⟩, ⟨1,19,true⟩, ⟨19,17,false⟩, ⟨17,30,true⟩, ⟨29,27,false⟩, ⟨27,30,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q020

namespace Q021

def coreRows : Rows := [2040, 1264, 120, 0, 0, 0, 0, 0, 0, 0, 0, 904]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 3, 3, 4, 5, 6, 7, 8, 9, 0, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 3, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 11, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 3, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 2, 4, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 0, 5, 6, 7, 8, 9, 10, 11], [9, 9, 9, 3, 9, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 11, 5, 6, 7, 8, 11, 10, 11], [3, 3, 3, 3, 3, 5, 6, 7, 8, 3, 10, 3], [0, 0, 0, 0, 0, 5, 6, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 1, 2, 5, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 10, 11], [8, 8, 8, 3, 4, 8, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 11, 6, 7, 11, 9, 10, 11], [3, 3, 3, 3, 4, 3, 6, 7, 3, 9, 10, 3], [0, 0, 0, 0, 4, 0, 6, 7, 0, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 6],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 6, 6, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 5, 0, 7, 8, 9, 10, 11]]⟩,
  ⟨[0, 1, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [3, 3, 2, 3, 4, 5, 6, 3, 8, 9, 10, 3], [0, 0, 2, 0, 4, 5, 6, 0, 8, 9, 10, 0]]⟩]
def tips : Fin 5 → Fin 12 := ![3, 4, 5, 6, 7]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 4]⟩, ⟨[0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 5]⟩, ⟨[0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[3, 0, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[4, 0, 5]⟩, ⟨[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[4, 0, 6]⟩, ⟨[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[4, 0, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[5, 0, 6]⟩, ⟨[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[5, 0, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[6, 0, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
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

def faces : Faces := [1, 2, 4, 8, 9, 12, 16, 17, 18, 20, 32, 33, 34, 36, 64, 65, 66, 68, 128, 129, 130, 256, 257, 512, 513, 1024, 1025, 1026, 2048, 2056, 2176, 2304, 2560]
def subdivision : Rows := [88639632, 135336192, 139808, 536870960, 0, 0, 896, 0, 0, 0, 14336, 0, 0, 0, 229376, 0, 0, 0, 1075314688, 0, 0, 2151677952, 0, 4311744512, 0, 201326592, 0, 0, 8053063680, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[66, 36, 2176, 9, 18, 2304, 1025, 65, 129, 20], [⟨3,4,true⟩, ⟨4,0,false⟩, ⟨10,13,true⟩, ⟨13,2,false⟩, ⟨2,9,true⟩, ⟨9,6,false⟩, ⟨6,8,true⟩, ⟨8,1,false⟩, ⟨1,16,true⟩, ⟨16,14,false⟩, ⟨14,15,true⟩, ⟨15,0,false⟩, ⟨21,31,true⟩, ⟨25,26,true⟩, ⟨26,0,false⟩, ⟨0,19,true⟩, ⟨19,18,false⟩, ⟨18,30,true⟩, ⟨30,28,false⟩, ⟨28,31,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[2056, 33, 34, 257, 130, 2560, 513, 12, 68, 17, 1026], [⟨6,7,true⟩, ⟨7,0,false⟩, ⟨14,17,true⟩, ⟨17,2,false⟩, ⟨2,5,true⟩, ⟨5,3,false⟩, ⟨3,29,true⟩, ⟨18,20,true⟩, ⟨20,1,false⟩, ⟨21,22,true⟩, ⟨22,0,false⟩, ⟨25,27,true⟩, ⟨27,1,false⟩, ⟨1,12,true⟩, ⟨12,10,false⟩, ⟨10,11,true⟩, ⟨11,0,false⟩, ⟨0,24,true⟩, ⟨24,23,false⟩, ⟨23,32,true⟩, ⟨29,28,false⟩, ⟨28,32,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q021

namespace Q022

def coreRows : Rows := [2040, 1560, 24, 0, 0, 0, 0, 0, 0, 0, 0, 488]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 4, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 0, 5, 6, 7, 8, 9, 10, 11], [8, 8, 8, 3, 8, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 11, 5, 6, 7, 11, 9, 10, 11], [3, 3, 3, 3, 3, 5, 6, 7, 3, 9, 10, 3], [0, 0, 0, 0, 0, 5, 6, 7, 0, 9, 10, 0]]⟩,
  ⟨[0, 1, 5, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 5, 11], [11, 11, 2, 3, 4, 11, 6, 7, 8, 9, 11, 11], [3, 3, 2, 3, 4, 3, 6, 7, 8, 9, 3, 3], [0, 0, 2, 0, 4, 0, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 6, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 9, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11], [6, 6, 2, 3, 4, 5, 6, 7, 8, 6, 10, 11], [11, 11, 2, 3, 4, 5, 11, 7, 8, 11, 10, 11], [3, 3, 2, 3, 4, 5, 3, 7, 8, 3, 10, 3], [0, 0, 2, 0, 4, 5, 0, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 3, 8, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 0, 8, 9, 10, 0]]⟩]
def tips : Fin 5 → Fin 12 := ![3, 5, 6, 7, 8]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[3, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[3, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[3, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[3, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[5, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[5, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[6, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256]]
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

def faces : Faces := [1, 2, 4, 8, 9, 10, 12, 16, 17, 18, 20, 32, 33, 64, 65, 128, 129, 256, 257, 512, 513, 514, 1024, 1025, 1026, 2048, 2056, 2080, 2112, 2176, 2304]
def subdivision : Rows := [9785616, 18874912, 1088, 67108976, 0, 0, 0, 1792, 0, 0, 0, 134221824, 0, 268451840, 0, 536936448, 0, 1074003968, 0, 3145728, 0, 0, 25165824, 0, 0, 2080374784, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[9, 2112, 33, 2176, 20, 10, 2304, 1026, 513, 18, 65], [⟨2,10,true⟩, ⟨10,7,false⟩, ⟨7,9,true⟩, ⟨9,1,false⟩, ⟨11,12,true⟩, ⟨12,0,false⟩, ⟨15,29,true⟩, ⟨17,30,true⟩, ⟨19,20,true⟩, ⟨20,0,false⟩, ⟨22,24,true⟩, ⟨24,1,false⟩, ⟨1,5,true⟩, ⟨5,3,false⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨0,14,true⟩, ⟨14,13,false⟩, ⟨13,28,true⟩, ⟨28,25,false⟩, ⟨29,25,false⟩, ⟨25,30,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1025, 514, 2080, 129, 2056, 17, 12, 257, 65, 9, 10], [⟨2,6,true⟩, ⟨6,3,false⟩, ⟨7,8,true⟩, ⟨8,0,false⟩, ⟨11,27,true⟩, ⟨13,14,true⟩, ⟨14,0,false⟩, ⟨15,16,true⟩, ⟨16,0,false⟩, ⟨17,18,true⟩, ⟨18,0,false⟩, ⟨19,21,true⟩, ⟨21,1,false⟩, ⟨1,5,true⟩, ⟨5,3,false⟩, ⟨22,23,true⟩, ⟨23,0,false⟩, ⟨0,4,true⟩, ⟨4,3,false⟩, ⟨3,26,true⟩, ⟨26,25,false⟩, ⟨25,27,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q022

namespace Q023

def coreRows : Rows := [2040, 1576, 56, 0, 0, 0, 0, 0, 0, 0, 0, 472]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 4, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 4, 3, 4, 5, 6, 7, 8, 9, 0, 11], [4, 4, 4, 3, 4, 5, 6, 7, 8, 9, 4, 11], [11, 11, 11, 3, 11, 5, 6, 7, 8, 9, 11, 11], [3, 3, 3, 3, 3, 5, 6, 7, 8, 9, 3, 3], [0, 0, 0, 0, 0, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 2, 5, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 10, 11], [8, 8, 8, 3, 4, 8, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 11, 6, 7, 11, 9, 10, 11], [3, 3, 3, 3, 4, 3, 6, 7, 3, 9, 10, 3], [0, 0, 0, 0, 4, 0, 6, 7, 0, 9, 10, 0]]⟩,
  ⟨[0, 1, 6, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 9, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11], [6, 6, 2, 3, 4, 5, 6, 7, 8, 6, 10, 11], [11, 11, 2, 3, 4, 5, 11, 7, 8, 11, 10, 11], [3, 3, 2, 3, 4, 5, 3, 7, 8, 3, 10, 3], [0, 0, 2, 0, 4, 5, 0, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 3, 8, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 0, 8, 9, 10, 0]]⟩]
def tips : Fin 5 → Fin 12 := ![3, 4, 6, 7, 8]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[3, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[3, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[3, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[4, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[4, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[4, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[6, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256], [0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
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

def faces : Faces := [1, 2, 4, 8, 9, 10, 12, 16, 17, 20, 32, 33, 34, 36, 64, 65, 128, 129, 256, 257, 512, 513, 514, 1024, 1025, 1026, 2048, 2056, 2064, 2112, 2176, 2304]
def subdivision : Rows := [19564816, 37752864, 8768, 134217840, 0, 0, 0, 268436224, 0, 0, 14336, 0, 0, 0, 536903680, 0, 1073872896, 0, 2148007936, 0, 6291456, 0, 0, 50331648, 0, 0, 4160749568, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[34, 1026, 2056, 2304, 33, 513, 10, 65, 12, 129, 20], [⟨7,9,true⟩, ⟨9,2,false⟩, ⟨2,6,true⟩, ⟨6,3,false⟩, ⟨14,15,true⟩, ⟨15,0,false⟩, ⟨16,17,true⟩, ⟨17,0,false⟩, ⟨18,31,true⟩, ⟨20,21,true⟩, ⟨21,0,false⟩, ⟨0,11,true⟩, ⟨11,10,false⟩, ⟨10,12,true⟩, ⟨12,1,false⟩, ⟨23,25,true⟩, ⟨25,1,false⟩, ⟨1,5,true⟩, ⟨5,3,false⟩, ⟨3,27,true⟩, ⟨27,26,false⟩, ⟨26,31,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1025, 9, 514, 2064, 2176, 2112, 257, 17, 36, 10, 12], [⟨10,13,true⟩, ⟨13,2,false⟩, ⟨2,6,true⟩, ⟨6,3,false⟩, ⟨14,29,true⟩, ⟨16,30,true⟩, ⟨18,19,true⟩, ⟨19,0,false⟩, ⟨20,22,true⟩, ⟨22,1,false⟩, ⟨1,5,true⟩, ⟨5,3,false⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨23,24,true⟩, ⟨24,0,false⟩, ⟨0,8,true⟩, ⟨8,7,false⟩, ⟨7,28,true⟩, ⟨28,26,false⟩, ⟨29,26,false⟩, ⟨26,30,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q023

end ThirteenShallowEightLowerTargets.LowerCores
