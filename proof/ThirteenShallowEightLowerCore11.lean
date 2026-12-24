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

namespace Q044

def coreRows : Rows := [2040, 56, 24, 0, 0, 0, 0, 0, 0, 0, 0, 2016]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 10, 11], [10, 10, 10, 10, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 11, 11], [5, 5, 5, 5, 4, 5, 6, 7, 8, 9, 5, 5], [0, 0, 0, 0, 4, 0, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 2, 4, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 0, 5, 6, 7, 8, 9, 10, 11], [9, 9, 9, 3, 9, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 11, 5, 6, 7, 8, 11, 10, 11], [5, 5, 5, 3, 5, 5, 6, 7, 8, 5, 10, 5], [0, 0, 0, 3, 0, 0, 6, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 1, 5, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 4, 11, 6, 7, 8, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 5], [0, 0, 2, 3, 4, 0, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 6, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 11, 7, 8, 9, 10, 11], [5, 1, 2, 3, 4, 5, 5, 7, 8, 9, 10, 5], [0, 1, 2, 3, 4, 0, 0, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [5, 1, 2, 3, 4, 5, 6, 5, 8, 9, 10, 5], [0, 1, 2, 3, 4, 0, 6, 0, 8, 9, 10, 0]]⟩,
  ⟨[0, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10, 11], [5, 1, 2, 3, 4, 5, 6, 7, 5, 9, 10, 5], [0, 1, 2, 3, 4, 0, 6, 7, 0, 9, 10, 0]]⟩]
def tips : Fin 6 → Fin 12 := ![5, 6, 7, 8, 9, 10]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[5, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[5, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[5, 0, 9]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[5, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[6, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[6, 0, 9]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[6, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[7, 0, 9]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[7, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[8, 0, 9]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[8, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[9, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024]]
def entry (i j : Fin 6) : CycleWitness 12 := table[6*i.val+j.val]?.getD ⟨[],0,[]⟩
theorem cocycle_checks : weights.all (fun w => decide (@CocycleRows 12 coreRows w)) = true := by decide +kernel
theorem weights_listed : ∀ i j : Fin 6, i < j → weights.contains (entry i j).weights = true := by decide +kernel
theorem paths_checked : ∀ i j : Fin 6, i < j → (entry i j).PathValid coreOrder (tips i) (tips j) := by decide +kernel
theorem entry_valid : ∀ i j : Fin 6, i < j → (entry i j).Valid coreOrder (tips i) (tips j) := by
  intro i j lt
  exact ⟨of_decide_eq_true (List.all_eq_true.mp cocycle_checks _
    (List.contains_iff_mem.mp (weights_listed i j lt))),paths_checked i j lt⟩

theorem ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder coreOrder)) 6 := by
  refine ⟨checkCategoricalPieces_sound coreOrder (pieces := cover) (by decide +kernel), ?_⟩
  intro c small charts
  have bound := ordinary_lower_of_cycle_bank coreOrder tips entry entry_valid charts
  omega

def faces : Faces := [1, 2, 4, 8, 9, 10, 12, 16, 17, 18, 20, 32, 33, 34, 64, 65, 128, 129, 256, 257, 512, 513, 1024, 1025, 2048, 2080, 2112, 2176, 2304, 2560, 3072]
def subdivision : Rows := [11178256, 8736, 1088, 112, 0, 0, 0, 1792, 0, 0, 0, 33566720, 0, 0, 67141632, 0, 134348800, 0, 268959744, 0, 538968064, 0, 1082130432, 0, 2113929216, 0, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[9, 2304, 33, 2560, 20, 10, 3072, 2080, 129, 18], [⟨2,10,true⟩, ⟨10,7,false⟩, ⟨7,9,true⟩, ⟨9,1,false⟩, ⟨1,5,true⟩, ⟨5,3,false⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨16,17,true⟩, ⟨17,0,false⟩, ⟨0,12,true⟩, ⟨12,11,false⟩, ⟨11,25,true⟩, ⟨18,28,true⟩, ⟨20,29,true⟩, ⟨22,30,true⟩, ⟨25,24,false⟩, ⟨28,24,false⟩, ⟨29,24,false⟩, ⟨24,30,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1025, 513, 2176, 65, 2112, 17, 257, 12, 34, 9, 10], [⟨2,6,true⟩, ⟨6,3,false⟩, ⟨7,8,true⟩, ⟨8,0,false⟩, ⟨11,13,true⟩, ⟨13,1,false⟩, ⟨1,5,true⟩, ⟨5,3,false⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨16,27,true⟩, ⟨18,19,true⟩, ⟨19,0,false⟩, ⟨20,21,true⟩, ⟨21,0,false⟩, ⟨22,23,true⟩, ⟨23,0,false⟩, ⟨0,15,true⟩, ⟨15,14,false⟩, ⟨14,26,true⟩, ⟨26,24,false⟩, ⟨24,27,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q044

namespace Q045

def coreRows : Rows := [2040, 56, 56, 0, 0, 0, 0, 0, 0, 0, 0, 1992]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 4, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 0, 5, 6, 7, 8, 9, 10, 11], [10, 10, 10, 3, 10, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 11, 5, 6, 7, 8, 9, 11, 11], [3, 3, 3, 3, 3, 5, 6, 7, 8, 9, 3, 3], [0, 0, 0, 0, 0, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 2, 5, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 10, 11], [9, 9, 9, 3, 4, 9, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 11, 6, 7, 8, 11, 10, 11], [3, 3, 3, 3, 4, 3, 6, 7, 8, 3, 10, 3], [0, 0, 0, 0, 4, 0, 6, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 6, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 11, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 3, 7, 8, 9, 10, 3], [0, 1, 2, 0, 4, 5, 0, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 3, 8, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 0, 8, 9, 10, 0]]⟩,
  ⟨[0, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 3, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 7, 0, 9, 10, 0]]⟩]
def tips : Fin 6 → Fin 12 := ![3, 6, 7, 8, 9, 10]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[3, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[3, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[3, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[3, 0, 9]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[3, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[6, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[6, 0, 9]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[6, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[7, 0, 9]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[7, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[8, 0, 9]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[8, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[9, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024]]
def entry (i j : Fin 6) : CycleWitness 12 := table[6*i.val+j.val]?.getD ⟨[],0,[]⟩
theorem cocycle_checks : weights.all (fun w => decide (@CocycleRows 12 coreRows w)) = true := by decide +kernel
theorem weights_listed : ∀ i j : Fin 6, i < j → weights.contains (entry i j).weights = true := by decide +kernel
theorem paths_checked : ∀ i j : Fin 6, i < j → (entry i j).PathValid coreOrder (tips i) (tips j) := by decide +kernel
theorem entry_valid : ∀ i j : Fin 6, i < j → (entry i j).Valid coreOrder (tips i) (tips j) := by
  intro i j lt
  exact ⟨of_decide_eq_true (List.all_eq_true.mp cocycle_checks _
    (List.contains_iff_mem.mp (weights_listed i j lt))),paths_checked i j lt⟩

theorem ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder coreOrder)) 6 := by
  refine ⟨checkCategoricalPieces_sound coreOrder (pieces := cover) (by decide +kernel), ?_⟩
  intro c small charts
  have bound := ordinary_lower_of_cycle_bank coreOrder tips entry entry_valid charts
  omega

def faces : Faces := [1, 2, 4, 8, 9, 10, 12, 16, 17, 18, 20, 32, 33, 34, 36, 64, 65, 128, 129, 256, 257, 512, 513, 1024, 1025, 2048, 2056, 2112, 2176, 2304, 2560, 3072]
def subdivision : Rows := [22352144, 8736, 17472, 67108976, 0, 0, 0, 1792, 0, 0, 0, 28672, 0, 0, 0, 134283264, 0, 268697600, 0, 537919488, 0, 1077936128, 0, 2164260864, 0, 4227858432, 0, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[33, 2056, 2112, 3072, 20, 257, 10, 129, 12, 34], [⟨7,10,true⟩, ⟨10,2,false⟩, ⟨2,6,true⟩, ⟨6,3,false⟩, ⟨15,27,true⟩, ⟨17,18,true⟩, ⟨18,0,false⟩, ⟨19,20,true⟩, ⟨20,0,false⟩, ⟨0,12,true⟩, ⟨12,11,false⟩, ⟨11,13,true⟩, ⟨13,1,false⟩, ⟨1,5,true⟩, ⟨5,3,false⟩, ⟨3,26,true⟩, ⟨23,31,true⟩, ⟨26,25,false⟩, ⟨27,25,false⟩, ⟨25,31,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1025, 9, 513, 2176, 2560, 2304, 17, 36, 65, 18, 12], [⟨1,9,true⟩, ⟨9,7,false⟩, ⟨7,8,true⟩, ⟨8,0,false⟩, ⟨11,14,true⟩, ⟨14,2,false⟩, ⟨2,6,true⟩, ⟨6,3,false⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨15,16,true⟩, ⟨16,0,false⟩, ⟨17,28,true⟩, ⟨19,29,true⟩, ⟨23,24,true⟩, ⟨24,0,false⟩, ⟨0,22,true⟩, ⟨22,21,false⟩, ⟨21,30,true⟩, ⟨28,25,false⟩, ⟨29,25,false⟩, ⟨25,30,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q045

namespace Q046

def coreRows : Rows := [2040, 104, 120, 0, 0, 0, 0, 0, 0, 0, 0, 1944]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 2, 4, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 1, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 11, 3, 11, 5, 6, 7, 8, 9, 10, 11], [3, 1, 3, 3, 3, 5, 6, 7, 8, 9, 10, 3], [0, 1, 0, 0, 0, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 5, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 10, 11], [10, 10, 10, 3, 4, 10, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 11, 6, 7, 8, 9, 11, 11], [3, 3, 3, 3, 4, 3, 6, 7, 8, 9, 3, 3], [0, 0, 0, 0, 4, 0, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 2, 6, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 6, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 5, 0, 7, 8, 9, 10, 11], [9, 9, 9, 3, 4, 5, 9, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 5, 11, 7, 8, 11, 10, 11], [3, 3, 3, 3, 4, 5, 3, 7, 8, 3, 10, 3], [0, 0, 0, 0, 4, 5, 0, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 3, 8, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 0, 8, 9, 10, 0]]⟩,
  ⟨[0, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 3, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 7, 0, 9, 10, 0]]⟩]
def tips : Fin 6 → Fin 12 := ![3, 4, 7, 8, 9, 10]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[3, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[3, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[3, 0, 9]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[3, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[4, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[4, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[4, 0, 9]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[4, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[7, 0, 9]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[7, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[8, 0, 9]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[8, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[9, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024], [0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def entry (i j : Fin 6) : CycleWitness 12 := table[6*i.val+j.val]?.getD ⟨[],0,[]⟩
theorem cocycle_checks : weights.all (fun w => decide (@CocycleRows 12 coreRows w)) = true := by decide +kernel
theorem weights_listed : ∀ i j : Fin 6, i < j → weights.contains (entry i j).weights = true := by decide +kernel
theorem paths_checked : ∀ i j : Fin 6, i < j → (entry i j).PathValid coreOrder (tips i) (tips j) := by decide +kernel
theorem entry_valid : ∀ i j : Fin 6, i < j → (entry i j).Valid coreOrder (tips i) (tips j) := by
  intro i j lt
  exact ⟨of_decide_eq_true (List.all_eq_true.mp cocycle_checks _
    (List.contains_iff_mem.mp (weights_listed i j lt))),paths_checked i j lt⟩

theorem ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder coreOrder)) 6 := by
  refine ⟨checkCategoricalPieces_sound coreOrder (pieces := cover) (by decide +kernel), ?_⟩
  intro c small charts
  have bound := ordinary_lower_of_cycle_bank coreOrder tips entry entry_valid charts
  omega

def faces : Faces := [1, 2, 4, 8, 9, 10, 12, 16, 17, 20, 32, 33, 34, 36, 64, 65, 66, 68, 128, 129, 256, 257, 512, 513, 1024, 1025, 2048, 2056, 2064, 2176, 2304, 2560, 3072]
def subdivision : Rows := [44599568, 69664, 139840, 134217840, 0, 0, 0, 268436224, 0, 0, 14336, 0, 0, 0, 229376, 0, 0, 0, 537395200, 0, 1075838976, 0, 2155872256, 0, 4328521728, 0, 8455716864, 0, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[2056, 17, 2064, 3072, 33, 129, 257, 65, 66, 36], [⟨1,16,true⟩, ⟨2,13,true⟩, ⟨3,27,true⟩, ⟨13,10,false⟩, ⟨10,11,true⟩, ⟨11,0,false⟩, ⟨16,14,false⟩, ⟨14,15,true⟩, ⟨15,0,false⟩, ⟨18,19,true⟩, ⟨19,0,false⟩, ⟨20,21,true⟩, ⟨21,0,false⟩, ⟨0,8,true⟩, ⟨8,7,false⟩, ⟨7,28,true⟩, ⟨24,32,true⟩, ⟨27,26,false⟩, ⟨28,26,false⟩, ⟨26,32,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1025, 9, 513, 2176, 2560, 2304, 10, 68, 34, 12, 20], [⟨7,9,true⟩, ⟨9,2,false⟩, ⟨10,12,true⟩, ⟨12,1,false⟩, ⟨1,5,true⟩, ⟨5,3,false⟩, ⟨14,17,true⟩, ⟨17,2,false⟩, ⟨2,6,true⟩, ⟨6,3,false⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨18,29,true⟩, ⟨20,30,true⟩, ⟨24,25,true⟩, ⟨25,0,false⟩, ⟨0,23,true⟩, ⟨23,22,false⟩, ⟨22,31,true⟩, ⟨29,26,false⟩, ⟨30,26,false⟩, ⟨26,31,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q046

namespace Q047

def coreRows : Rows := [2040, 112, 56, 0, 0, 0, 0, 0, 0, 0, 0, 1992]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 2, 3, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 11, 11, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 3, 3, 4, 5, 6, 7, 8, 9, 10, 3], [0, 1, 0, 0, 4, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 4, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 0, 5, 6, 7, 8, 9, 10, 11], [10, 10, 10, 3, 10, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 11, 5, 6, 7, 8, 9, 11, 11], [3, 3, 3, 3, 3, 5, 6, 7, 8, 9, 3, 3], [0, 0, 0, 0, 0, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 2, 5, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 10, 11], [9, 9, 9, 3, 4, 9, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 11, 6, 7, 8, 11, 10, 11], [3, 3, 3, 3, 4, 3, 6, 7, 8, 3, 10, 3], [0, 0, 0, 0, 4, 0, 6, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 1, 6, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 4, 5, 11, 7, 8, 9, 10, 11], [3, 3, 2, 3, 4, 5, 3, 7, 8, 9, 10, 3], [0, 0, 2, 0, 4, 5, 0, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 3, 8, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 0, 8, 9, 10, 0]]⟩,
  ⟨[0, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 3, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 7, 0, 9, 10, 0]]⟩]
def tips : Fin 6 → Fin 12 := ![3, 6, 7, 8, 9, 10]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[3, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[3, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[3, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[3, 0, 9]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[3, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[6, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[6, 0, 9]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[6, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[7, 0, 9]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[7, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[8, 0, 9]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[8, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[9, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024]]
def entry (i j : Fin 6) : CycleWitness 12 := table[6*i.val+j.val]?.getD ⟨[],0,[]⟩
theorem cocycle_checks : weights.all (fun w => decide (@CocycleRows 12 coreRows w)) = true := by decide +kernel
theorem weights_listed : ∀ i j : Fin 6, i < j → weights.contains (entry i j).weights = true := by decide +kernel
theorem paths_checked : ∀ i j : Fin 6, i < j → (entry i j).PathValid coreOrder (tips i) (tips j) := by decide +kernel
theorem entry_valid : ∀ i j : Fin 6, i < j → (entry i j).Valid coreOrder (tips i) (tips j) := by
  intro i j lt
  exact ⟨of_decide_eq_true (List.all_eq_true.mp cocycle_checks _
    (List.contains_iff_mem.mp (weights_listed i j lt))),paths_checked i j lt⟩

theorem ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder coreOrder)) 6 := by
  refine ⟨checkCategoricalPieces_sound coreOrder (pieces := cover) (by decide +kernel), ?_⟩
  intro c small charts
  have bound := ordinary_lower_of_cycle_bank coreOrder tips entry entry_valid charts
  omega

def faces : Faces := [1, 2, 4, 8, 9, 12, 16, 17, 18, 20, 32, 33, 34, 36, 64, 65, 66, 128, 129, 256, 257, 512, 513, 1024, 1025, 2048, 2056, 2112, 2176, 2304, 2560, 3072]
def subdivision : Rows := [22317200, 69888, 8736, 67108912, 0, 0, 896, 0, 0, 0, 14336, 0, 0, 0, 134316032, 0, 0, 268697600, 0, 537919488, 0, 1077936128, 0, 2164260864, 0, 4227858432, 0, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[34, 2056, 2112, 3072, 33, 257, 12, 129, 17, 36], [⟨1,12,true⟩, ⟨6,7,true⟩, ⟨7,0,false⟩, ⟨12,10,false⟩, ⟨14,27,true⟩, ⟨17,18,true⟩, ⟨18,0,false⟩, ⟨19,20,true⟩, ⟨20,0,false⟩, ⟨0,11,true⟩, ⟨11,10,false⟩, ⟨10,13,true⟩, ⟨13,2,false⟩, ⟨2,5,true⟩, ⟨5,3,false⟩, ⟨3,26,true⟩, ⟨23,31,true⟩, ⟨26,25,false⟩, ⟨27,25,false⟩, ⟨25,31,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1025, 9, 513, 2176, 2560, 2304, 18, 65, 66, 20], [⟨2,9,true⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨9,6,false⟩, ⟨6,8,true⟩, ⟨8,1,false⟩, ⟨1,16,true⟩, ⟨16,14,false⟩, ⟨14,15,true⟩, ⟨15,0,false⟩, ⟨17,28,true⟩, ⟨19,29,true⟩, ⟨23,24,true⟩, ⟨24,0,false⟩, ⟨0,22,true⟩, ⟨22,21,false⟩, ⟨21,30,true⟩, ⟨28,25,false⟩, ⟨29,25,false⟩, ⟨25,30,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q047

end ThirteenShallowEightLowerTargets.LowerCores
