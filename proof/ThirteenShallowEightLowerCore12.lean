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

namespace Q048

def coreRows : Rows := [2040, 224, 120, 0, 0, 0, 0, 0, 0, 0, 0, 1944]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 2, 3, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 11, 11, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 3, 3, 4, 5, 6, 7, 8, 9, 10, 3], [0, 1, 0, 0, 4, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 2, 4, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 1, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 11, 3, 11, 5, 6, 7, 8, 9, 10, 11], [3, 1, 3, 3, 3, 5, 6, 7, 8, 9, 10, 3], [0, 1, 0, 0, 0, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 5, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 10, 11], [10, 10, 10, 3, 4, 10, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 11, 6, 7, 8, 9, 11, 11], [3, 3, 3, 3, 4, 3, 6, 7, 8, 9, 3, 3], [0, 0, 0, 0, 4, 0, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 2, 6, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 6, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 5, 0, 7, 8, 9, 10, 11], [9, 9, 9, 3, 4, 5, 9, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 5, 11, 7, 8, 11, 10, 11], [3, 3, 3, 3, 4, 5, 3, 7, 8, 3, 10, 3], [0, 0, 0, 0, 4, 5, 0, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 1, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [3, 3, 2, 3, 4, 5, 6, 3, 8, 9, 10, 3], [0, 0, 2, 0, 4, 5, 6, 0, 8, 9, 10, 0]]⟩,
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

def faces : Faces := [1, 2, 4, 8, 9, 12, 16, 17, 20, 32, 33, 34, 36, 64, 65, 66, 68, 128, 129, 130, 256, 257, 512, 513, 1024, 1025, 2048, 2056, 2064, 2176, 2304, 2560, 3072]
def subdivision : Rows := [44319888, 559104, 69920, 134217776, 0, 0, 268435840, 0, 0, 7168, 0, 0, 0, 114688, 0, 0, 0, 537657344, 0, 0, 1075838976, 0, 2155872256, 0, 4328521728, 0, 8455716864, 0, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[1025, 20, 33, 2560, 12, 2304, 129, 68, 9, 2064], [⟨9,10,true⟩, ⟨10,0,false⟩, ⟨13,16,true⟩, ⟨16,2,false⟩, ⟨17,18,true⟩, ⟨18,0,false⟩, ⟨20,30,true⟩, ⟨22,31,true⟩, ⟨24,25,true⟩, ⟨25,0,false⟩, ⟨0,4,true⟩, ⟨4,3,false⟩, ⟨3,5,true⟩, ⟨5,2,false⟩, ⟨2,8,true⟩, ⟨8,6,false⟩, ⟨6,28,true⟩, ⟨28,26,false⟩, ⟨30,26,false⟩, ⟨26,31,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[3072, 130, 36, 34, 65, 17, 66, 513, 257, 2056, 2176], [⟨2,12,true⟩, ⟨3,27,true⟩, ⟨6,7,true⟩, ⟨7,0,false⟩, ⟨12,9,false⟩, ⟨9,11,true⟩, ⟨11,1,false⟩, ⟨20,21,true⟩, ⟨21,0,false⟩, ⟨22,23,true⟩, ⟨23,0,false⟩, ⟨0,14,true⟩, ⟨14,13,false⟩, ⟨13,15,true⟩, ⟨15,1,false⟩, ⟨1,19,true⟩, ⟨19,17,false⟩, ⟨17,29,true⟩, ⟨24,32,true⟩, ⟨27,26,false⟩, ⟨29,26,false⟩, ⟨26,32,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q048

namespace Q049

def coreRows : Rows := [2040, 1048, 24, 0, 0, 0, 0, 0, 0, 0, 0, 1000]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 4, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 0, 5, 6, 7, 8, 9, 10, 11], [9, 9, 9, 3, 9, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 11, 5, 6, 7, 8, 11, 10, 11], [3, 3, 3, 3, 3, 5, 6, 7, 8, 3, 10, 3], [0, 0, 0, 0, 0, 5, 6, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 1, 5, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 5, 11], [11, 11, 2, 3, 4, 11, 6, 7, 8, 9, 11, 11], [3, 3, 2, 3, 4, 3, 6, 7, 8, 9, 3, 3], [0, 0, 2, 0, 4, 0, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 6, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 11, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 3, 7, 8, 9, 10, 3], [0, 1, 2, 0, 4, 5, 0, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 3, 8, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 0, 8, 9, 10, 0]]⟩,
  ⟨[0, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 3, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 7, 0, 9, 10, 0]]⟩]
def tips : Fin 6 → Fin 12 := ![3, 5, 6, 7, 8, 9]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[3, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[3, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[3, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[3, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[3, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[5, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[5, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[5, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[6, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[6, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[7, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[8, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512]]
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

def faces : Faces := [1, 2, 4, 8, 9, 10, 12, 16, 17, 18, 20, 32, 33, 64, 65, 128, 129, 256, 257, 512, 513, 1024, 1025, 1026, 2048, 2056, 2080, 2112, 2176, 2304, 2560]
def subdivision : Rows := [5591312, 8389152, 1088, 33554544, 0, 0, 0, 1792, 0, 0, 0, 67112960, 0, 134234112, 0, 268500992, 0, 537133056, 0, 1074790400, 0, 12582912, 0, 0, 2113929216, 0, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[9, 2176, 33, 2304, 20, 10, 2560, 2056, 18], [⟨2,10,true⟩, ⟨10,7,false⟩, ⟨7,9,true⟩, ⟨9,1,false⟩, ⟨1,5,true⟩, ⟨5,3,false⟩, ⟨11,12,true⟩, ⟨12,0,false⟩, ⟨0,4,true⟩, ⟨4,3,false⟩, ⟨3,25,true⟩, ⟨15,28,true⟩, ⟨17,29,true⟩, ⟨19,30,true⟩, ⟨25,24,false⟩, ⟨28,24,false⟩, ⟨29,24,false⟩, ⟨24,30,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1026, 1025, 2112, 129, 2080, 17, 513, 12, 257, 65, 9], [⟨1,23,true⟩, ⟨2,6,true⟩, ⟨6,3,false⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨7,8,true⟩, ⟨8,0,false⟩, ⟨11,26,true⟩, ⟨15,16,true⟩, ⟨16,0,false⟩, ⟨17,18,true⟩, ⟨18,0,false⟩, ⟨19,20,true⟩, ⟨20,0,false⟩, ⟨23,21,false⟩, ⟨21,22,true⟩, ⟨22,0,false⟩, ⟨0,14,true⟩, ⟨14,13,false⟩, ⟨13,27,true⟩, ⟨26,24,false⟩, ⟨24,27,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q049

namespace Q050

def coreRows : Rows := [2040, 1064, 56, 0, 0, 0, 0, 0, 0, 0, 0, 984]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 4, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 4, 3, 4, 5, 6, 7, 8, 9, 0, 11], [4, 4, 4, 3, 4, 5, 6, 7, 8, 9, 4, 11], [11, 11, 11, 3, 11, 5, 6, 7, 8, 9, 11, 11], [3, 3, 3, 3, 3, 5, 6, 7, 8, 9, 3, 3], [0, 0, 0, 0, 0, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 2, 5, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 10, 11], [9, 9, 9, 3, 4, 9, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 11, 6, 7, 8, 11, 10, 11], [3, 3, 3, 3, 4, 3, 6, 7, 8, 3, 10, 3], [0, 0, 0, 0, 4, 0, 6, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 6, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 11, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 3, 7, 8, 9, 10, 3], [0, 1, 2, 0, 4, 5, 0, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 3, 8, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 0, 8, 9, 10, 0]]⟩,
  ⟨[0, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 3, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 7, 0, 9, 10, 0]]⟩]
def tips : Fin 6 → Fin 12 := ![3, 4, 6, 7, 8, 9]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[3, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[3, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[3, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[3, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[4, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[4, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[4, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[4, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[6, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[6, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[7, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[8, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512], [0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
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

def faces : Faces := [1, 2, 4, 8, 9, 10, 12, 16, 17, 20, 32, 33, 34, 36, 64, 65, 128, 129, 256, 257, 512, 513, 1024, 1025, 1026, 2048, 2056, 2064, 2112, 2176, 2304, 2560]
def subdivision : Rows := [11176208, 16781344, 8768, 67108976, 0, 0, 0, 134218496, 0, 0, 14336, 0, 0, 0, 268468224, 0, 537001984, 0, 1074266112, 0, 2149580800, 0, 25165824, 0, 0, 4227858432, 0, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[17, 2056, 2112, 2304, 2064, 129, 34, 10, 12], [⟨2,6,true⟩, ⟨6,3,false⟩, ⟨10,12,true⟩, ⟨12,1,false⟩, ⟨1,5,true⟩, ⟨5,3,false⟩, ⟨3,26,true⟩, ⟨14,28,true⟩, ⟨16,17,true⟩, ⟨17,0,false⟩, ⟨0,8,true⟩, ⟨8,7,false⟩, ⟨7,27,true⟩, ⟨18,30,true⟩, ⟨26,25,false⟩, ⟨27,25,false⟩, ⟨28,25,false⟩, ⟨25,30,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[33, 1025, 36, 2560, 257, 9, 1026, 2176, 65, 513, 20], [⟨1,24,true⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨7,9,true⟩, ⟨9,2,false⟩, ⟨2,13,true⟩, ⟨13,10,false⟩, ⟨10,11,true⟩, ⟨11,0,false⟩, ⟨14,15,true⟩, ⟨15,0,false⟩, ⟨16,29,true⟩, ⟨18,19,true⟩, ⟨19,0,false⟩, ⟨24,22,false⟩, ⟨22,23,true⟩, ⟨23,0,false⟩, ⟨0,21,true⟩, ⟨21,20,false⟩, ⟨20,31,true⟩, ⟨29,25,false⟩, ⟨25,31,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q050

namespace Q051

def coreRows : Rows := [2040, 1072, 24, 0, 0, 0, 0, 0, 0, 0, 0, 1000]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 3, 3, 4, 5, 6, 7, 8, 9, 0, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 3, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 11, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 3, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 2, 4, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 0, 5, 6, 7, 8, 9, 10, 11], [9, 9, 9, 3, 9, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 11, 5, 6, 7, 8, 11, 10, 11], [3, 3, 3, 3, 3, 5, 6, 7, 8, 3, 10, 3], [0, 0, 0, 0, 0, 5, 6, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 1, 5, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 4, 11, 6, 7, 8, 9, 10, 11], [3, 3, 2, 3, 4, 3, 6, 7, 8, 9, 10, 3], [0, 0, 2, 0, 4, 0, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 6, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 11, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 3, 7, 8, 9, 10, 3], [0, 1, 2, 0, 4, 5, 0, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 3, 8, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 0, 8, 9, 10, 0]]⟩,
  ⟨[0, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 3, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 7, 0, 9, 10, 0]]⟩]
def tips : Fin 6 → Fin 12 := ![3, 5, 6, 7, 8, 9]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[3, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[3, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[3, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[3, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[3, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[5, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[5, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[5, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[6, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[6, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[7, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[8, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512]]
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

def faces : Faces := [1, 2, 4, 8, 9, 12, 16, 17, 18, 20, 32, 33, 34, 64, 65, 128, 129, 256, 257, 512, 513, 1024, 1025, 1026, 2048, 2056, 2080, 2112, 2176, 2304, 2560]
def subdivision : Rows := [5589136, 8392960, 544, 33554480, 0, 0, 896, 0, 0, 0, 67115008, 0, 0, 134234112, 0, 268500992, 0, 537133056, 0, 1074790400, 0, 12582912, 0, 0, 2113929216, 0, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[9, 2176, 34, 2304, 33, 12, 2560, 2056, 17], [⟨1,12,true⟩, ⟨2,5,true⟩, ⟨5,3,false⟩, ⟨6,7,true⟩, ⟨7,0,false⟩, ⟨12,10,false⟩, ⟨10,11,true⟩, ⟨11,0,false⟩, ⟨0,4,true⟩, ⟨4,3,false⟩, ⟨3,25,true⟩, ⟨15,28,true⟩, ⟨17,29,true⟩, ⟨19,30,true⟩, ⟨25,24,false⟩, ⟨28,24,false⟩, ⟨29,24,false⟩, ⟨24,30,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1026, 1025, 2112, 129, 2080, 18, 513, 257, 65, 20], [⟨2,9,true⟩, ⟨9,6,false⟩, ⟨6,8,true⟩, ⟨8,1,false⟩, ⟨1,23,true⟩, ⟨10,26,true⟩, ⟨15,16,true⟩, ⟨16,0,false⟩, ⟨17,18,true⟩, ⟨18,0,false⟩, ⟨19,20,true⟩, ⟨20,0,false⟩, ⟨23,21,false⟩, ⟨21,22,true⟩, ⟨22,0,false⟩, ⟨0,14,true⟩, ⟨14,13,false⟩, ⟨13,27,true⟩, ⟨26,24,false⟩, ⟨24,27,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q051

end ThirteenShallowEightLowerTargets.LowerCores
