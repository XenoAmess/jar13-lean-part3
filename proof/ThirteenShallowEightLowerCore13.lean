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

namespace Q052

def coreRows : Rows := [2040, 1096, 120, 0, 0, 0, 0, 0, 0, 0, 0, 952]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 4, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 4, 3, 4, 5, 6, 7, 8, 9, 0, 11], [4, 4, 4, 3, 4, 5, 6, 7, 8, 9, 4, 11], [11, 11, 11, 3, 11, 5, 6, 7, 8, 9, 11, 11], [3, 3, 3, 3, 3, 5, 6, 7, 8, 9, 3, 3], [0, 0, 0, 0, 0, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 2, 5, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 1, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 11, 3, 4, 11, 6, 7, 8, 9, 10, 11], [3, 1, 3, 3, 4, 3, 6, 7, 8, 9, 10, 3], [0, 1, 0, 0, 4, 0, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 6, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 6, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 5, 0, 7, 8, 9, 10, 11], [9, 9, 9, 3, 4, 5, 9, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 5, 11, 7, 8, 11, 10, 11], [3, 3, 3, 3, 4, 5, 3, 7, 8, 3, 10, 3], [0, 0, 0, 0, 4, 5, 0, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 3, 8, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 0, 8, 9, 10, 0]]⟩,
  ⟨[0, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 3, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 7, 0, 9, 10, 0]]⟩]
def tips : Fin 6 → Fin 12 := ![3, 4, 5, 7, 8, 9]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 4]⟩, ⟨[0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[3, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[3, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[3, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[4, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[4, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[4, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[5, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[5, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[7, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[8, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512], [0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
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

def faces : Faces := [1, 2, 4, 8, 9, 10, 12, 16, 17, 20, 32, 33, 36, 64, 65, 66, 68, 128, 129, 256, 257, 512, 513, 1024, 1025, 1026, 2048, 2056, 2064, 2080, 2176, 2304, 2560]
def subdivision : Rows := [22300944, 33587232, 70208, 134217840, 0, 0, 0, 268436224, 0, 0, 536877056, 0, 0, 114688, 0, 0, 0, 1074003968, 0, 2148532224, 0, 4299161600, 0, 50331648, 0, 0, 8455716864, 0, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[1026, 2176, 2560, 17, 20, 66, 1025, 33, 2056, 12, 257], [⟨10,11,true⟩, ⟨11,0,false⟩, ⟨13,15,true⟩, ⟨15,1,false⟩, ⟨1,25,true⟩, ⟨17,30,true⟩, ⟨19,20,true⟩, ⟨20,0,false⟩, ⟨21,32,true⟩, ⟨25,23,false⟩, ⟨23,24,true⟩, ⟨24,0,false⟩, ⟨0,8,true⟩, ⟨8,7,false⟩, ⟨7,9,true⟩, ⟨9,2,false⟩, ⟨2,6,true⟩, ⟨6,3,false⟩, ⟨3,27,true⟩, ⟨27,26,false⟩, ⟨30,26,false⟩, ⟨26,32,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[2080, 36, 65, 513, 129, 10, 9, 68, 2064, 2304], [⟨1,5,true⟩, ⟨5,3,false⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨7,28,true⟩, ⟨17,18,true⟩, ⟨18,0,false⟩, ⟨19,31,true⟩, ⟨21,22,true⟩, ⟨22,0,false⟩, ⟨0,14,true⟩, ⟨14,13,false⟩, ⟨13,16,true⟩, ⟨16,2,false⟩, ⟨2,12,true⟩, ⟨12,10,false⟩, ⟨10,29,true⟩, ⟨28,26,false⟩, ⟨29,26,false⟩, ⟨26,31,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q052

namespace Q053

def coreRows : Rows := [2040, 1120, 56, 0, 0, 0, 0, 0, 0, 0, 0, 984]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 3, 3, 4, 5, 6, 7, 8, 9, 0, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 3, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 11, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 3, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 2, 4, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 1, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 11, 3, 11, 5, 6, 7, 8, 9, 10, 11], [3, 1, 3, 3, 3, 5, 6, 7, 8, 9, 10, 3], [0, 1, 0, 0, 0, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 5, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 10, 11], [9, 9, 9, 3, 4, 9, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 11, 6, 7, 8, 11, 10, 11], [3, 3, 3, 3, 4, 3, 6, 7, 8, 3, 10, 3], [0, 0, 0, 0, 4, 0, 6, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 1, 6, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 4, 5, 11, 7, 8, 9, 10, 11], [3, 3, 2, 3, 4, 5, 3, 7, 8, 9, 10, 3], [0, 0, 2, 0, 4, 5, 0, 7, 8, 9, 10, 0]]⟩,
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

def faces : Faces := [1, 2, 4, 8, 9, 12, 16, 17, 20, 32, 33, 34, 36, 64, 65, 66, 128, 129, 256, 257, 512, 513, 1024, 1025, 1026, 2048, 2056, 2064, 2112, 2176, 2304, 2560]
def subdivision : Rows := [11158672, 16812032, 4384, 67108912, 0, 0, 134218112, 0, 0, 7168, 0, 0, 0, 268484608, 0, 0, 537001984, 0, 1074266112, 0, 2149580800, 0, 25165824, 0, 0, 4227858432, 0, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[66, 129, 9, 33, 2560, 12, 65, 2064, 20, 1026], [⟨9,10,true⟩, ⟨10,0,false⟩, ⟨16,17,true⟩, ⟨17,0,false⟩, ⟨20,31,true⟩, ⟨22,24,true⟩, ⟨24,1,false⟩, ⟨1,15,true⟩, ⟨15,13,false⟩, ⟨13,14,true⟩, ⟨14,0,false⟩, ⟨0,4,true⟩, ⟨4,3,false⟩, ⟨3,5,true⟩, ⟨5,2,false⟩, ⟨2,8,true⟩, ⟨8,6,false⟩, ⟨6,27,true⟩, ⟨27,25,false⟩, ⟨25,31,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[2304, 513, 36, 17, 2176, 34, 2056, 1025, 257, 2112, 12], [⟨1,11,true⟩, ⟨6,7,true⟩, ⟨7,0,false⟩, ⟨11,9,false⟩, ⟨9,12,true⟩, ⟨12,2,false⟩, ⟨2,5,true⟩, ⟨5,3,false⟩, ⟨3,26,true⟩, ⟨13,28,true⟩, ⟨16,29,true⟩, ⟨20,21,true⟩, ⟨21,0,false⟩, ⟨22,23,true⟩, ⟨23,0,false⟩, ⟨0,19,true⟩, ⟨19,18,false⟩, ⟨18,30,true⟩, ⟨26,25,false⟩, ⟨28,25,false⟩, ⟨29,25,false⟩, ⟨25,30,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q053

namespace Q054

def coreRows : Rows := [2040, 1216, 120, 0, 0, 0, 0, 0, 0, 0, 0, 952]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 3, 3, 4, 5, 6, 7, 8, 9, 0, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 3, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 11, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 3, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 2, 4, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 1, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 11, 3, 11, 5, 6, 7, 8, 9, 10, 11], [3, 1, 3, 3, 3, 5, 6, 7, 8, 9, 10, 3], [0, 1, 0, 0, 0, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 2, 5, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 1, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 11, 3, 4, 11, 6, 7, 8, 9, 10, 11], [3, 1, 3, 3, 4, 3, 6, 7, 8, 9, 10, 3], [0, 1, 0, 0, 4, 0, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 6, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 6, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 5, 0, 7, 8, 9, 10, 11], [9, 9, 9, 3, 4, 5, 9, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 5, 11, 7, 8, 11, 10, 11], [3, 3, 3, 3, 4, 5, 3, 7, 8, 3, 10, 3], [0, 0, 0, 0, 4, 5, 0, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 1, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [3, 3, 2, 3, 4, 5, 6, 3, 8, 9, 10, 3], [0, 0, 2, 0, 4, 5, 6, 0, 8, 9, 10, 0]]⟩,
  ⟨[0, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 3, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 7, 0, 9, 10, 0]]⟩]
def tips : Fin 6 → Fin 12 := ![3, 4, 5, 7, 8, 9]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 4]⟩, ⟨[0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[3, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[3, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[3, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[4, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[4, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[4, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[5, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[5, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[7, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[8, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512], [0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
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

def faces : Faces := [1, 2, 4, 8, 9, 12, 16, 17, 20, 32, 33, 36, 64, 65, 66, 68, 128, 129, 130, 256, 257, 512, 513, 1024, 1025, 1026, 2048, 2056, 2064, 2080, 2176, 2304, 2560]
def subdivision : Rows := [22160528, 33832960, 35104, 134217776, 0, 0, 268435840, 0, 0, 536873984, 0, 0, 57344, 0, 0, 0, 1074135040, 0, 0, 2148532224, 0, 4299161600, 0, 50331648, 0, 0, 8455716864, 0, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[36, 2064, 2560, 65, 12, 257, 129, 2176, 2056, 66], [⟨1,14,true⟩, ⟨6,28,true⟩, ⟨9,11,true⟩, ⟨11,2,false⟩, ⟨2,5,true⟩, ⟨5,3,false⟩, ⟨3,27,true⟩, ⟨14,12,false⟩, ⟨12,13,true⟩, ⟨13,0,false⟩, ⟨19,20,true⟩, ⟨20,0,false⟩, ⟨0,17,true⟩, ⟨17,16,false⟩, ⟨16,30,true⟩, ⟨21,32,true⟩, ⟨27,26,false⟩, ⟨28,26,false⟩, ⟨30,26,false⟩, ⟨26,32,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1025, 68, 33, 2080, 513, 1026, 20, 130, 2304, 9, 17], [⟨3,4,true⟩, ⟨4,0,false⟩, ⟨12,15,true⟩, ⟨15,2,false⟩, ⟨2,8,true⟩, ⟨8,6,false⟩, ⟨6,7,true⟩, ⟨7,0,false⟩, ⟨16,18,true⟩, ⟨18,1,false⟩, ⟨1,25,true⟩, ⟨19,31,true⟩, ⟨21,22,true⟩, ⟨22,0,false⟩, ⟨25,23,false⟩, ⟨23,24,true⟩, ⟨24,0,false⟩, ⟨0,10,true⟩, ⟨10,9,false⟩, ⟨9,29,true⟩, ⟨29,26,false⟩, ⟨26,31,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q054

namespace Q055

def coreRows : Rows := [2040, 1272, 120, 0, 0, 0, 0, 0, 0, 0, 0, 896]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 10, 11], [9, 9, 9, 9, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 11, 10, 11], [7, 7, 7, 7, 4, 5, 6, 7, 8, 7, 10, 7], [0, 0, 0, 0, 4, 5, 6, 0, 8, 0, 10, 0]]⟩,
  ⟨[0, 1, 2, 4, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 0, 5, 6, 7, 8, 9, 10, 11], [8, 8, 8, 3, 8, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 11, 5, 6, 7, 11, 9, 10, 11], [7, 7, 7, 3, 7, 5, 6, 7, 7, 9, 10, 7], [0, 0, 0, 3, 0, 5, 6, 0, 0, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 5],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 10, 11]]⟩,
  ⟨[0, 1, 2, 6],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 6, 6, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 5, 0, 7, 8, 9, 10, 11]]⟩,
  ⟨[0, 1, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [7, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10, 7], [0, 0, 2, 3, 4, 5, 6, 0, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11]]⟩]
def tips : Fin 6 → Fin 12 := ![3, 4, 5, 6, 7, 10]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[3, 0, 4]⟩, ⟨[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[3, 0, 5]⟩, ⟨[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[3, 0, 6]⟩, ⟨[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[3, 0, 7]⟩, ⟨[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[3, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[4, 0, 5]⟩, ⟨[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[4, 0, 6]⟩, ⟨[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[4, 0, 7]⟩, ⟨[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[4, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[5, 0, 6]⟩, ⟨[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[5, 0, 7]⟩, ⟨[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[5, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[6, 0, 7]⟩, ⟨[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[6, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[7, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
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

def faces : Faces := [1, 2, 4, 8, 9, 10, 12, 16, 17, 18, 20, 32, 33, 34, 36, 64, 65, 66, 68, 128, 129, 130, 256, 257, 512, 513, 1024, 1025, 1026, 2048, 2176, 2304, 2560]
def subdivision : Rows := [177279248, 270672416, 279616, 112, 0, 0, 0, 1792, 0, 0, 0, 28672, 0, 0, 0, 458752, 0, 0, 0, 1076887552, 0, 0, 2155872256, 0, 4328521728, 0, 402653184, 0, 0, 7516192768, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[20, 1026, 66, 513, 33, 65, 12, 129, 2560, 17, 257], [⟨3,6,true⟩, ⟨6,2,false⟩, ⟨2,10,true⟩, ⟨10,7,false⟩, ⟨7,8,true⟩, ⟨8,0,false⟩, ⟨11,12,true⟩, ⟨12,0,false⟩, ⟨19,20,true⟩, ⟨20,0,false⟩, ⟨22,23,true⟩, ⟨23,0,false⟩, ⟨26,28,true⟩, ⟨28,1,false⟩, ⟨1,17,true⟩, ⟨17,15,false⟩, ⟨15,16,true⟩, ⟨16,0,false⟩, ⟨0,25,true⟩, ⟨25,24,false⟩, ⟨24,32,true⟩, ⟨29,32,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[2304, 68, 130, 36, 9, 1025, 18, 10, 34, 2176], [⟨7,9,true⟩, ⟨9,1,false⟩, ⟨15,18,true⟩, ⟨18,2,false⟩, ⟨2,14,true⟩, ⟨14,11,false⟩, ⟨11,13,true⟩, ⟨13,1,false⟩, ⟨22,31,true⟩, ⟨26,27,true⟩, ⟨27,0,false⟩, ⟨0,4,true⟩, ⟨4,3,false⟩, ⟨3,5,true⟩, ⟨5,1,false⟩, ⟨1,21,true⟩, ⟨21,19,false⟩, ⟨19,30,true⟩, ⟨30,29,false⟩, ⟨29,31,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q055

end ThirteenShallowEightLowerTargets.LowerCores
