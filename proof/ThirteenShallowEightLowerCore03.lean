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

namespace Q012

def coreRows : Rows := [2040, 240, 120, 0, 0, 0, 0, 0, 0, 0, 0, 1928]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 2, 3, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 11, 11, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 3, 3, 4, 5, 6, 7, 8, 9, 10, 3], [0, 1, 0, 0, 4, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 4, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 0, 5, 6, 7, 8, 9, 10, 11], [10, 10, 10, 3, 10, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 11, 5, 6, 7, 8, 9, 11, 11], [3, 3, 3, 3, 3, 5, 6, 7, 8, 9, 3, 3], [0, 0, 0, 0, 0, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 2, 5, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 10, 11], [9, 9, 9, 3, 4, 9, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 11, 6, 7, 8, 11, 10, 11], [3, 3, 3, 3, 4, 3, 6, 7, 8, 3, 10, 3], [0, 0, 0, 0, 4, 0, 6, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 1, 2, 6, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 6, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 5, 0, 7, 8, 9, 10, 11], [8, 8, 8, 3, 4, 5, 8, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 5, 11, 7, 11, 9, 10, 11], [3, 3, 3, 3, 4, 5, 3, 7, 3, 9, 10, 3], [0, 0, 0, 0, 4, 5, 0, 7, 0, 9, 10, 0]]⟩,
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

def faces : Faces := [1, 2, 4, 8, 9, 12, 16, 17, 18, 20, 32, 33, 34, 36, 64, 65, 66, 68, 128, 129, 130, 256, 257, 512, 513, 1024, 1025, 2048, 2056, 2176, 2304, 2560, 3072]
def subdivision : Rows := [88639632, 1118464, 139808, 268435504, 0, 0, 896, 0, 0, 0, 14336, 0, 0, 0, 229376, 0, 0, 0, 538443776, 0, 0, 1077936128, 0, 2164260864, 0, 4362076160, 0, 8321499136, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[18, 2176, 129, 66, 3072, 2560, 33, 68, 12, 9], [⟨6,8,true⟩, ⟨8,1,false⟩, ⟨1,16,true⟩, ⟨10,11,true⟩, ⟨11,0,false⟩, ⟨16,14,false⟩, ⟨14,17,true⟩, ⟨17,2,false⟩, ⟨2,5,true⟩, ⟨5,3,false⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨0,19,true⟩, ⟨19,18,false⟩, ⟨18,29,true⟩, ⟨23,31,true⟩, ⟨25,32,true⟩, ⟨29,27,false⟩, ⟨31,27,false⟩, ⟨27,32,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[2304, 2056, 513, 17, 257, 1025, 20, 36, 65, 34, 130], [⟨3,28,true⟩, ⟨14,15,true⟩, ⟨15,0,false⟩, ⟨18,20,true⟩, ⟨20,1,false⟩, ⟨1,12,true⟩, ⟨12,10,false⟩, ⟨10,13,true⟩, ⟨13,2,false⟩, ⟨2,9,true⟩, ⟨9,6,false⟩, ⟨6,7,true⟩, ⟨7,0,false⟩, ⟨23,24,true⟩, ⟨24,0,false⟩, ⟨25,26,true⟩, ⟨26,0,false⟩, ⟨0,22,true⟩, ⟨22,21,false⟩, ⟨21,30,true⟩, ⟨28,27,false⟩, ⟨27,30,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q012

namespace Q013

def coreRows : Rows := [2040, 248, 120, 0, 0, 0, 0, 0, 0, 0, 0, 1920]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 10, 11], [10, 10, 10, 10, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 11, 11], [7, 7, 7, 7, 4, 5, 6, 7, 8, 9, 7, 7], [0, 0, 0, 0, 4, 5, 6, 0, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 2, 4, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 0, 5, 6, 7, 8, 9, 10, 11], [9, 9, 9, 3, 9, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 11, 5, 6, 7, 8, 11, 10, 11], [7, 7, 7, 3, 7, 5, 6, 7, 8, 7, 10, 7], [0, 0, 0, 3, 0, 5, 6, 0, 8, 0, 10, 0]]⟩,
  ⟨[0, 1, 2, 5, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 10, 11], [8, 8, 8, 3, 4, 8, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 11, 6, 7, 11, 9, 10, 11], [7, 7, 7, 3, 4, 7, 6, 7, 7, 9, 10, 7], [0, 0, 0, 3, 4, 0, 6, 0, 0, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 6],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 6, 6, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 5, 0, 7, 8, 9, 10, 11]]⟩,
  ⟨[0, 1, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [7, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10, 7], [0, 0, 2, 3, 4, 5, 6, 0, 8, 9, 10, 0]]⟩]
def tips : Fin 5 → Fin 12 := ![3, 4, 5, 6, 7]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[3, 0, 4]⟩, ⟨[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[3, 0, 5]⟩, ⟨[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[3, 0, 6]⟩, ⟨[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[3, 0, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[4, 0, 5]⟩, ⟨[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[4, 0, 6]⟩, ⟨[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[4, 0, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[5, 0, 6]⟩, ⟨[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[5, 0, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[6, 0, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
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

def faces : Faces := [1, 2, 4, 8, 9, 10, 12, 16, 17, 18, 20, 32, 33, 34, 36, 64, 65, 66, 68, 128, 129, 130, 256, 257, 512, 513, 1024, 1025, 2048, 2176, 2304, 2560, 3072]
def subdivision : Rows := [177279248, 2236960, 279616, 112, 0, 0, 0, 1792, 0, 0, 0, 28672, 0, 0, 0, 458752, 0, 0, 0, 540016640, 0, 0, 1082130432, 0, 2181038080, 0, 4429185024, 0, 8053063680, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[130, 1025, 20, 36, 65, 513, 68, 34, 9, 257], [⟨3,4,true⟩, ⟨4,0,false⟩, ⟨7,10,true⟩, ⟨10,2,false⟩, ⟨19,21,true⟩, ⟨21,1,false⟩, ⟨1,13,true⟩, ⟨13,11,false⟩, ⟨11,14,true⟩, ⟨14,2,false⟩, ⟨2,18,true⟩, ⟨18,15,false⟩, ⟨15,16,true⟩, ⟨16,0,false⟩, ⟨22,23,true⟩, ⟨23,0,false⟩, ⟨24,25,true⟩, ⟨25,0,false⟩, ⟨0,27,true⟩, ⟨26,27,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[33, 129, 2176, 2304, 2560, 10, 17, 12, 66, 3072, 18], [⟨2,6,true⟩, ⟨6,3,false⟩, ⟨3,5,true⟩, ⟨5,1,false⟩, ⟨11,12,true⟩, ⟨12,0,false⟩, ⟨15,17,true⟩, ⟨17,1,false⟩, ⟨1,9,true⟩, ⟨9,7,false⟩, ⟨7,8,true⟩, ⟨8,0,false⟩, ⟨0,20,true⟩, ⟨20,19,false⟩, ⟨19,29,true⟩, ⟨22,30,true⟩, ⟨24,31,true⟩, ⟨26,32,true⟩, ⟨29,28,false⟩, ⟨30,28,false⟩, ⟨31,28,false⟩, ⟨28,32,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q013

namespace Q014

def coreRows : Rows := [2040, 1080, 24, 0, 0, 0, 0, 0, 0, 0, 0, 992]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 10, 11], [9, 9, 9, 9, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 11, 10, 11], [5, 5, 5, 5, 4, 5, 6, 7, 8, 5, 10, 5], [0, 0, 0, 0, 4, 0, 6, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 1, 2, 4, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 0, 5, 6, 7, 8, 9, 10, 11], [8, 8, 8, 3, 8, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 11, 5, 6, 7, 11, 9, 10, 11], [5, 5, 5, 3, 5, 5, 6, 7, 5, 9, 10, 5], [0, 0, 0, 3, 0, 0, 6, 7, 0, 9, 10, 0]]⟩,
  ⟨[0, 1, 5, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 4, 11, 6, 7, 8, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 5], [0, 0, 2, 3, 4, 0, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 6, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 6, 11], [11, 11, 2, 3, 4, 5, 11, 7, 8, 9, 11, 11], [5, 5, 2, 3, 4, 5, 5, 7, 8, 9, 5, 5], [0, 0, 2, 3, 4, 0, 0, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [5, 1, 2, 3, 4, 5, 6, 5, 8, 9, 10, 5], [0, 1, 2, 3, 4, 0, 6, 0, 8, 9, 10, 0]]⟩]
def tips : Fin 5 → Fin 12 := ![5, 6, 7, 8, 9]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[5, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[5, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[5, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[6, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[6, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[7, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[8, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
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

def faces : Faces := [1, 2, 4, 8, 9, 10, 12, 16, 17, 18, 20, 32, 33, 34, 64, 65, 128, 129, 256, 257, 512, 513, 1024, 1025, 1026, 2048, 2080, 2112, 2176, 2304, 2560]
def subdivision : Rows := [11178256, 16785952, 1088, 112, 0, 0, 0, 1792, 0, 0, 0, 67121152, 0, 0, 134250496, 0, 268566528, 0, 537395200, 0, 1075838976, 0, 25165824, 0, 0, 2080374784, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[9, 2176, 33, 2304, 20, 10, 2560, 1026, 257, 18], [⟨2,10,true⟩, ⟨10,7,false⟩, ⟨7,9,true⟩, ⟨9,1,false⟩, ⟨11,12,true⟩, ⟨12,0,false⟩, ⟨16,28,true⟩, ⟨20,30,true⟩, ⟨22,24,true⟩, ⟨24,1,false⟩, ⟨1,5,true⟩, ⟨5,3,false⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨0,19,true⟩, ⟨19,18,false⟩, ⟨18,29,true⟩, ⟨28,25,false⟩, ⟨29,25,false⟩, ⟨25,30,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1025, 513, 2112, 65, 2080, 17, 12, 129, 34, 9], [⟨1,13,true⟩, ⟨2,6,true⟩, ⟨6,3,false⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨7,8,true⟩, ⟨8,0,false⟩, ⟨13,11,false⟩, ⟨11,26,true⟩, ⟨16,17,true⟩, ⟨17,0,false⟩, ⟨20,21,true⟩, ⟨21,0,false⟩, ⟨22,23,true⟩, ⟨23,0,false⟩, ⟨0,15,true⟩, ⟨15,14,false⟩, ⟨14,27,true⟩, ⟨26,25,false⟩, ⟨25,27,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q014

namespace Q015

def coreRows : Rows := [2040, 1080, 56, 0, 0, 0, 0, 0, 0, 0, 0, 968]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 4, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 0, 5, 6, 7, 8, 9, 10, 11], [9, 9, 9, 3, 9, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 11, 5, 6, 7, 8, 11, 10, 11], [3, 3, 3, 3, 3, 5, 6, 7, 8, 3, 10, 3], [0, 0, 0, 0, 0, 5, 6, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 1, 2, 5, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 10, 11], [8, 8, 8, 3, 4, 8, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 11, 6, 7, 11, 9, 10, 11], [3, 3, 3, 3, 4, 3, 6, 7, 3, 9, 10, 3], [0, 0, 0, 0, 4, 0, 6, 7, 0, 9, 10, 0]]⟩,
  ⟨[0, 1, 6, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 6, 11], [11, 11, 2, 3, 4, 5, 11, 7, 8, 9, 11, 11], [3, 3, 2, 3, 4, 5, 3, 7, 8, 9, 3, 3], [0, 0, 2, 0, 4, 5, 0, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 3, 8, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 0, 8, 9, 10, 0]]⟩]
def tips : Fin 5 → Fin 12 := ![3, 6, 7, 8, 9]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[3, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[3, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[3, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[3, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[6, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[6, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[7, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[8, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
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

def faces : Faces := [1, 2, 4, 8, 9, 10, 12, 16, 17, 18, 20, 32, 33, 34, 36, 64, 65, 128, 129, 256, 257, 512, 513, 1024, 1025, 1026, 2048, 2056, 2112, 2176, 2304, 2560]
def subdivision : Rows := [22352144, 33563168, 17472, 134217840, 0, 0, 0, 1792, 0, 0, 0, 28672, 0, 0, 0, 268500992, 0, 537133056, 0, 1074790400, 0, 2151677952, 0, 50331648, 0, 0, 4160749568, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[33, 1026, 2056, 2560, 20, 257, 10, 12, 65, 34], [⟨7,10,true⟩, ⟨10,2,false⟩, ⟨2,6,true⟩, ⟨6,3,false⟩, ⟨15,16,true⟩, ⟨16,0,false⟩, ⟨19,20,true⟩, ⟨20,0,false⟩, ⟨0,12,true⟩, ⟨12,11,false⟩, ⟨11,13,true⟩, ⟨13,1,false⟩, ⟨21,31,true⟩, ⟨23,25,true⟩, ⟨25,1,false⟩, ⟨1,5,true⟩, ⟨5,3,false⟩, ⟨3,27,true⟩, ⟨27,26,false⟩, ⟨26,31,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1025, 9, 513, 2112, 2304, 2176, 129, 17, 36, 18, 12], [⟨1,9,true⟩, ⟨9,7,false⟩, ⟨7,8,true⟩, ⟨8,0,false⟩, ⟨11,14,true⟩, ⟨14,2,false⟩, ⟨2,6,true⟩, ⟨6,3,false⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨15,28,true⟩, ⟨19,30,true⟩, ⟨21,22,true⟩, ⟨22,0,false⟩, ⟨23,24,true⟩, ⟨24,0,false⟩, ⟨0,18,true⟩, ⟨18,17,false⟩, ⟨17,29,true⟩, ⟨28,26,false⟩, ⟨29,26,false⟩, ⟨26,30,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q015

end ThirteenShallowEightLowerTargets.LowerCores
