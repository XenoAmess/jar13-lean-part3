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

namespace Q060

def coreRows : Rows := [2040, 1600, 56, 0, 0, 0, 0, 0, 0, 0, 0, 504]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 3, 3, 4, 5, 6, 7, 8, 9, 0, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 3, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 11, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 3, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 2, 4, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 9, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 9, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 4, 3, 4, 5, 6, 7, 8, 0, 10, 11], [4, 4, 4, 3, 4, 5, 6, 7, 8, 4, 10, 11], [11, 11, 11, 3, 11, 5, 6, 7, 8, 11, 10, 11], [3, 3, 3, 3, 3, 5, 6, 7, 8, 3, 10, 3], [0, 0, 0, 0, 0, 5, 6, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 2, 5, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 1, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 11, 3, 4, 11, 6, 7, 8, 9, 10, 11], [3, 1, 3, 3, 4, 3, 6, 7, 8, 9, 10, 3], [0, 1, 0, 0, 4, 0, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 6, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 4, 5, 11, 7, 8, 9, 10, 11], [3, 3, 2, 3, 4, 5, 3, 7, 8, 9, 10, 3], [0, 0, 2, 0, 4, 5, 0, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 3, 8, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 0, 8, 9, 10, 0]]⟩,
  ⟨[0, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 3, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 7, 0, 9, 10, 0]]⟩]
def tips : Fin 6 → Fin 12 := ![3, 4, 5, 6, 7, 8]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 4]⟩, ⟨[0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[3, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[3, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[3, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[4, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[4, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[4, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[5, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[5, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[6, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256], [0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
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

def faces : Faces := [1, 2, 4, 8, 9, 12, 16, 17, 20, 32, 33, 36, 64, 65, 66, 128, 129, 256, 257, 512, 513, 514, 1024, 1025, 1026, 2048, 2056, 2064, 2080, 2112, 2176, 2304]
def subdivision : Rows := [9774224, 18890752, 2336, 67108912, 0, 0, 134218112, 0, 0, 268438528, 0, 0, 536895488, 0, 0, 1073807360, 0, 2147745792, 0, 3145728, 0, 0, 25165824, 0, 0, 4227858432, 0, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[2176, 2080, 2112, 513, 33, 9, 2064, 257, 12, 1025], [⟨2,5,true⟩, ⟨5,3,false⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨6,27,true⟩, ⟨12,29,true⟩, ⟨15,30,true⟩, ⟨17,18,true⟩, ⟨18,0,false⟩, ⟨19,20,true⟩, ⟨20,0,false⟩, ⟨22,23,true⟩, ⟨23,0,false⟩, ⟨0,10,true⟩, ⟨10,9,false⟩, ⟨9,28,true⟩, ⟨27,25,false⟩, ⟨28,25,false⟩, ⟨29,25,false⟩, ⟨25,30,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[514, 2304, 129, 17, 20, 2056, 66, 65, 1026, 36, 9], [⟨9,11,true⟩, ⟨11,2,false⟩, ⟨2,8,true⟩, ⟨8,6,false⟩, ⟨6,7,true⟩, ⟨7,0,false⟩, ⟨15,16,true⟩, ⟨16,0,false⟩, ⟨17,31,true⟩, ⟨19,21,true⟩, ⟨21,1,false⟩, ⟨22,24,true⟩, ⟨24,1,false⟩, ⟨1,14,true⟩, ⟨14,12,false⟩, ⟨12,13,true⟩, ⟨13,0,false⟩, ⟨0,4,true⟩, ⟨4,3,false⟩, ⟨3,26,true⟩, ⟨26,25,false⟩, ⟨25,31,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q060

namespace Q061

def coreRows : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 510]
theorem coreOrder : StrictOrder 10 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 9],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [1, 1, 2, 3, 4, 5, 6, 7, 8, 9], [9, 9, 2, 3, 4, 5, 6, 7, 8, 9], [1, 1, 2, 3, 4, 5, 6, 7, 8, 1], [0, 0, 2, 3, 4, 5, 6, 7, 8, 0]]⟩,
  ⟨[0, 2, 9],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [2, 1, 2, 3, 4, 5, 6, 7, 8, 9], [9, 1, 9, 3, 4, 5, 6, 7, 8, 9], [1, 1, 1, 3, 4, 5, 6, 7, 8, 1], [0, 0, 0, 3, 4, 5, 6, 7, 8, 0]]⟩,
  ⟨[0, 3, 9],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9], [9, 1, 2, 9, 4, 5, 6, 7, 8, 9], [1, 1, 2, 1, 4, 5, 6, 7, 8, 1], [0, 0, 2, 0, 4, 5, 6, 7, 8, 0]]⟩,
  ⟨[0, 4, 9],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9], [9, 1, 2, 3, 9, 5, 6, 7, 8, 9], [1, 1, 2, 3, 1, 5, 6, 7, 8, 1], [0, 0, 2, 3, 0, 5, 6, 7, 8, 0]]⟩,
  ⟨[0, 5, 9],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9], [9, 1, 2, 3, 4, 9, 6, 7, 8, 9], [1, 1, 2, 3, 4, 1, 6, 7, 8, 1], [0, 0, 2, 3, 4, 0, 6, 7, 8, 0]]⟩,
  ⟨[0, 6, 9],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9], [9, 1, 2, 3, 4, 5, 9, 7, 8, 9], [1, 1, 2, 3, 4, 5, 1, 7, 8, 1], [0, 0, 2, 3, 4, 5, 0, 7, 8, 0]]⟩,
  ⟨[0, 7, 9],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9], [9, 1, 2, 3, 4, 5, 6, 9, 8, 9], [1, 1, 2, 3, 4, 5, 6, 1, 8, 1], [0, 0, 2, 3, 4, 5, 6, 0, 8, 0]]⟩,
  ⟨[0, 8, 9],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9], [9, 1, 2, 3, 4, 5, 6, 7, 9, 9], [1, 1, 2, 3, 4, 5, 6, 7, 1, 1], [0, 0, 2, 3, 4, 5, 6, 7, 0, 0]]⟩]
def tips : Fin 8 → Fin 10 := ![1, 2, 3, 4, 5, 6, 7, 8]
def table : List (CycleWitness 10) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 4],9,[1, 0, 2]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 8],9,[1, 0, 3]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 16],9,[1, 0, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 32],9,[1, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 64],9,[1, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 128],9,[1, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 256],9,[1, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 8],9,[2, 0, 3]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 16],9,[2, 0, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 32],9,[2, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 64],9,[2, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 128],9,[2, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 256],9,[2, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 16],9,[3, 0, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 32],9,[3, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 64],9,[3, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 128],9,[3, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 256],9,[3, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 32],9,[4, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 64],9,[4, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 128],9,[4, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 256],9,[4, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 64],9,[5, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 128],9,[5, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 256],9,[5, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 128],9,[6, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 256],9,[6, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 256],9,[7, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 4], [0, 0, 0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 32], [0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 256]]
def entry (i j : Fin 8) : CycleWitness 10 := table[8*i.val+j.val]?.getD ⟨[],0,[]⟩
theorem cocycle_checks : weights.all (fun w => decide (@CocycleRows 10 coreRows w)) = true := by decide +kernel
theorem weights_listed : ∀ i j : Fin 8, i < j → weights.contains (entry i j).weights = true := by decide +kernel
theorem paths_checked : ∀ i j : Fin 8, i < j → (entry i j).PathValid coreOrder (tips i) (tips j) := by decide +kernel
theorem entry_valid : ∀ i j : Fin 8, i < j → (entry i j).Valid coreOrder (tips i) (tips j) := by
  intro i j lt
  exact ⟨of_decide_eq_true (List.all_eq_true.mp cocycle_checks _
    (List.contains_iff_mem.mp (weights_listed i j lt))),paths_checked i j lt⟩

theorem ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder coreOrder)) 8 := by
  refine ⟨checkCategoricalPieces_sound coreOrder (pieces := cover) (by decide +kernel), ?_⟩
  intro c small charts
  have bound := ordinary_lower_of_cycle_bank coreOrder tips entry entry_valid charts
  omega

def faces : Faces := [1, 2, 3, 4, 5, 8, 9, 16, 17, 32, 33, 64, 65, 128, 129, 256, 257, 512, 514, 516, 520, 528, 544, 576, 640, 768]
def subdivision : Rows := [87380, 262148, 0, 524304, 0, 1048640, 0, 2097408, 0, 4195328, 0, 8392704, 0, 16793600, 0, 33619968, 0, 66846720, 0, 0, 0, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[514, 65, 129, 528, 768, 17, 520, 33], [⟨1,18,true⟩, ⟨5,20,true⟩, ⟨9,10,true⟩, ⟨10,0,false⟩, ⟨11,12,true⟩, ⟨12,0,false⟩, ⟨13,14,true⟩, ⟨14,0,false⟩, ⟨0,8,true⟩, ⟨8,7,false⟩, ⟨7,21,true⟩, ⟨15,25,true⟩, ⟨18,17,false⟩, ⟨20,17,false⟩, ⟨21,17,false⟩, ⟨17,25,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[3, 257, 516, 9, 576, 544, 640, 5], [⟨1,2,true⟩, ⟨2,0,false⟩, ⟨5,6,true⟩, ⟨6,0,false⟩, ⟨9,22,true⟩, ⟨11,23,true⟩, ⟨13,24,true⟩, ⟨15,16,true⟩, ⟨16,0,false⟩, ⟨0,4,true⟩, ⟨4,3,false⟩, ⟨3,19,true⟩, ⟨19,17,false⟩, ⟨22,17,false⟩, ⟨23,17,false⟩, ⟨17,24,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 8 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q061

namespace Q062

def coreRows : Rows := [1020, 12, 0, 0, 0, 0, 0, 0, 0, 0, 1020]
theorem coreOrder : StrictOrder 11 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 10, 10, 3, 4, 5, 6, 7, 8, 9, 10], [2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 2], [0, 0, 0, 3, 4, 5, 6, 7, 8, 9, 0]]⟩,
  ⟨[0, 1, 3, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 10, 2, 10, 4, 5, 6, 7, 8, 9, 10], [2, 2, 2, 2, 4, 5, 6, 7, 8, 9, 2], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 0]]⟩,
  ⟨[0, 4, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 1, 2, 3, 10, 5, 6, 7, 8, 9, 10], [2, 1, 2, 3, 2, 5, 6, 7, 8, 9, 2], [0, 1, 0, 3, 0, 5, 6, 7, 8, 9, 0]]⟩,
  ⟨[0, 5, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 1, 2, 3, 4, 10, 6, 7, 8, 9, 10], [2, 1, 2, 3, 4, 2, 6, 7, 8, 9, 2], [0, 1, 0, 3, 4, 0, 6, 7, 8, 9, 0]]⟩,
  ⟨[0, 6, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 1, 2, 3, 4, 5, 10, 7, 8, 9, 10], [2, 1, 2, 3, 4, 5, 2, 7, 8, 9, 2], [0, 1, 0, 3, 4, 5, 0, 7, 8, 9, 0]]⟩,
  ⟨[0, 7, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 1, 2, 3, 4, 5, 6, 10, 8, 9, 10], [2, 1, 2, 3, 4, 5, 6, 2, 8, 9, 2], [0, 1, 0, 3, 4, 5, 6, 0, 8, 9, 0]]⟩,
  ⟨[0, 8, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 1, 2, 3, 4, 5, 6, 7, 10, 9, 10], [2, 1, 2, 3, 4, 5, 6, 7, 2, 9, 2], [0, 1, 0, 3, 4, 5, 6, 7, 0, 9, 0]]⟩,
  ⟨[0, 9, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 1, 2, 3, 4, 5, 6, 7, 8, 10, 10], [2, 1, 2, 3, 4, 5, 6, 7, 8, 2, 2], [0, 1, 0, 3, 4, 5, 6, 7, 8, 0, 0]]⟩]
def tips : Fin 8 → Fin 11 := ![2, 3, 4, 5, 6, 7, 8, 9]
def table : List (CycleWitness 11) := [⟨[],0,[]⟩, ⟨[0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[2, 0, 3]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16],10,[2, 0, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],10,[2, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],10,[2, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],10,[2, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],10,[2, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],10,[2, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16],10,[3, 0, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],10,[3, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],10,[3, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],10,[3, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],10,[3, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],10,[3, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],10,[4, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],10,[4, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],10,[4, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],10,[4, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],10,[4, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],10,[5, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],10,[5, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],10,[5, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],10,[5, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],10,[6, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],10,[6, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],10,[6, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],10,[7, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],10,[7, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],10,[8, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512], [0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def entry (i j : Fin 8) : CycleWitness 11 := table[8*i.val+j.val]?.getD ⟨[],0,[]⟩
theorem cocycle_checks : weights.all (fun w => decide (@CocycleRows 11 coreRows w)) = true := by decide +kernel
theorem weights_listed : ∀ i j : Fin 8, i < j → weights.contains (entry i j).weights = true := by decide +kernel
theorem paths_checked : ∀ i j : Fin 8, i < j → (entry i j).PathValid coreOrder (tips i) (tips j) := by decide +kernel
theorem entry_valid : ∀ i j : Fin 8, i < j → (entry i j).Valid coreOrder (tips i) (tips j) := by
  intro i j lt
  exact ⟨of_decide_eq_true (List.all_eq_true.mp cocycle_checks _
    (List.contains_iff_mem.mp (weights_listed i j lt))),paths_checked i j lt⟩

theorem ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder coreOrder)) 8 := by
  refine ⟨checkCategoricalPieces_sound coreOrder (pieces := cover) (by decide +kernel), ?_⟩
  intro c small charts
  have bound := ordinary_lower_of_cycle_bank coreOrder tips entry entry_valid charts
  omega

def faces : Faces := [1, 2, 4, 5, 6, 8, 9, 10, 16, 17, 32, 33, 64, 65, 128, 129, 256, 257, 512, 513, 1024, 1028, 1032, 1040, 1056, 1088, 1152, 1280, 1536]
def subdivision : Rows := [698952, 144, 2097176, 0, 0, 4194496, 0, 0, 8389120, 0, 16779264, 0, 33562624, 0, 67141632, 0, 134348800, 0, 268959744, 0, 534773760, 0, 0, 0, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[5, 1152, 65, 1280, 33, 1088, 1536, 6, 17], [⟨1,4,true⟩, ⟨4,2,false⟩, ⟨2,3,true⟩, ⟨3,0,false⟩, ⟨8,9,true⟩, ⟨9,0,false⟩, ⟨10,11,true⟩, ⟨11,0,false⟩, ⟨0,13,true⟩, ⟨13,12,false⟩, ⟨12,25,true⟩, ⟨14,26,true⟩, ⟨16,27,true⟩, ⟨18,28,true⟩, ⟨25,20,false⟩, ⟨26,20,false⟩, ⟨27,20,false⟩, ⟨20,28,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1040, 1032, 9, 257, 1056, 10, 1028, 513, 129], [⟨1,7,true⟩, ⟨2,21,true⟩, ⟨7,5,false⟩, ⟨8,23,true⟩, ⟨10,24,true⟩, ⟨14,15,true⟩, ⟨15,0,false⟩, ⟨16,17,true⟩, ⟨17,0,false⟩, ⟨18,19,true⟩, ⟨19,0,false⟩, ⟨0,6,true⟩, ⟨6,5,false⟩, ⟨5,22,true⟩, ⟨21,20,false⟩, ⟨22,20,false⟩, ⟨23,20,false⟩, ⟨20,24,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 8 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q062

namespace Q063

def coreRows : Rows := [1020, 28, 0, 0, 0, 0, 0, 0, 0, 0, 1020]
theorem coreOrder : StrictOrder 11 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 10, 10, 3, 4, 5, 6, 7, 8, 9, 10], [2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 2], [0, 0, 0, 3, 4, 5, 6, 7, 8, 9, 0]]⟩,
  ⟨[0, 1, 3, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 10, 2, 10, 4, 5, 6, 7, 8, 9, 10], [2, 2, 2, 2, 4, 5, 6, 7, 8, 9, 2], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 0]]⟩,
  ⟨[0, 1, 4, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 10, 2, 3, 10, 5, 6, 7, 8, 9, 10], [2, 2, 2, 3, 2, 5, 6, 7, 8, 9, 2], [0, 0, 0, 3, 0, 5, 6, 7, 8, 9, 0]]⟩,
  ⟨[0, 5, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 1, 2, 3, 4, 10, 6, 7, 8, 9, 10], [2, 1, 2, 3, 4, 2, 6, 7, 8, 9, 2], [0, 1, 0, 3, 4, 0, 6, 7, 8, 9, 0]]⟩,
  ⟨[0, 6, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 1, 2, 3, 4, 5, 10, 7, 8, 9, 10], [2, 1, 2, 3, 4, 5, 2, 7, 8, 9, 2], [0, 1, 0, 3, 4, 5, 0, 7, 8, 9, 0]]⟩,
  ⟨[0, 7, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 1, 2, 3, 4, 5, 6, 10, 8, 9, 10], [2, 1, 2, 3, 4, 5, 6, 2, 8, 9, 2], [0, 1, 0, 3, 4, 5, 6, 0, 8, 9, 0]]⟩,
  ⟨[0, 8, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 1, 2, 3, 4, 5, 6, 7, 10, 9, 10], [2, 1, 2, 3, 4, 5, 6, 7, 2, 9, 2], [0, 1, 0, 3, 4, 5, 6, 7, 0, 9, 0]]⟩,
  ⟨[0, 9, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 1, 2, 3, 4, 5, 6, 7, 8, 10, 10], [2, 1, 2, 3, 4, 5, 6, 7, 8, 2, 2], [0, 1, 0, 3, 4, 5, 6, 7, 8, 0, 0]]⟩]
def tips : Fin 8 → Fin 11 := ![2, 3, 4, 5, 6, 7, 8, 9]
def table : List (CycleWitness 11) := [⟨[],0,[]⟩, ⟨[0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[2, 0, 3]⟩, ⟨[0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[2, 0, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],10,[2, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],10,[2, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],10,[2, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],10,[2, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],10,[2, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[3, 0, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],10,[3, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],10,[3, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],10,[3, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],10,[3, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],10,[3, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],10,[4, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],10,[4, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],10,[4, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],10,[4, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],10,[4, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],10,[5, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],10,[5, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],10,[5, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],10,[5, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],10,[6, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],10,[6, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],10,[6, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],10,[7, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],10,[7, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],10,[8, 0, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512], [0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def entry (i j : Fin 8) : CycleWitness 11 := table[8*i.val+j.val]?.getD ⟨[],0,[]⟩
theorem cocycle_checks : weights.all (fun w => decide (@CocycleRows 11 coreRows w)) = true := by decide +kernel
theorem weights_listed : ∀ i j : Fin 8, i < j → weights.contains (entry i j).weights = true := by decide +kernel
theorem paths_checked : ∀ i j : Fin 8, i < j → (entry i j).PathValid coreOrder (tips i) (tips j) := by decide +kernel
theorem entry_valid : ∀ i j : Fin 8, i < j → (entry i j).Valid coreOrder (tips i) (tips j) := by
  intro i j lt
  exact ⟨of_decide_eq_true (List.all_eq_true.mp cocycle_checks _
    (List.contains_iff_mem.mp (weights_listed i j lt))),paths_checked i j lt⟩

theorem ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder coreOrder)) 8 := by
  refine ⟨checkCategoricalPieces_sound coreOrder (pieces := cover) (by decide +kernel), ?_⟩
  intro c small charts
  have bound := ordinary_lower_of_cycle_bank coreOrder tips entry entry_valid charts
  omega

def faces : Faces := [1, 2, 4, 5, 6, 8, 9, 10, 16, 17, 18, 32, 33, 64, 65, 128, 129, 256, 257, 512, 513, 1024, 1028, 1032, 1040, 1056, 1088, 1152, 1280, 1536]
def subdivision : Rows := [1397320, 1168, 4194328, 0, 0, 8388800, 0, 0, 16778752, 0, 0, 33558528, 0, 67125248, 0, 134283264, 0, 268697600, 0, 537919488, 0, 1069547520, 0, 0, 0, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[5, 1152, 33, 1280, 18, 6, 1536, 1040, 65], [⟨11,12,true⟩, ⟨12,0,false⟩, ⟨13,14,true⟩, ⟨14,0,false⟩, ⟨0,3,true⟩, ⟨3,2,false⟩, ⟨2,4,true⟩, ⟨4,1,false⟩, ⟨1,10,true⟩, ⟨10,8,false⟩, ⟨8,24,true⟩, ⟨15,27,true⟩, ⟨17,28,true⟩, ⟨19,29,true⟩, ⟨24,21,false⟩, ⟨27,21,false⟩, ⟨28,21,false⟩, ⟨21,29,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1032, 1028, 1088, 129, 1056, 10, 513, 9, 257, 17], [⟨1,7,true⟩, ⟨2,22,true⟩, ⟨7,5,false⟩, ⟨8,9,true⟩, ⟨9,0,false⟩, ⟨11,25,true⟩, ⟨13,26,true⟩, ⟨15,16,true⟩, ⟨16,0,false⟩, ⟨17,18,true⟩, ⟨18,0,false⟩, ⟨19,20,true⟩, ⟨20,0,false⟩, ⟨0,6,true⟩, ⟨6,5,false⟩, ⟨5,23,true⟩, ⟨22,21,false⟩, ⟨23,21,false⟩, ⟨25,21,false⟩, ⟨21,26,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 8 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q063

end ThirteenShallowEightLowerTargets.LowerCores
