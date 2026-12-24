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

namespace Q056

def coreRows : Rows := [2040, 1544, 24, 0, 0, 0, 0, 0, 0, 0, 0, 504]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 4, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 4, 3, 4, 5, 6, 7, 8, 9, 0, 11], [4, 4, 4, 3, 4, 5, 6, 7, 8, 9, 4, 11], [11, 11, 11, 3, 11, 5, 6, 7, 8, 9, 11, 11], [3, 3, 3, 3, 3, 5, 6, 7, 8, 9, 3, 3], [0, 0, 0, 0, 0, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 5, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 9, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 5, 10, 11], [11, 11, 2, 3, 4, 11, 6, 7, 8, 11, 10, 11], [3, 3, 2, 3, 4, 3, 6, 7, 8, 3, 10, 3], [0, 0, 2, 0, 4, 0, 6, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 6, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 11, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 3, 7, 8, 9, 10, 3], [0, 1, 2, 0, 4, 5, 0, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 3, 8, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 0, 8, 9, 10, 0]]⟩,
  ⟨[0, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 3, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 7, 0, 9, 10, 0]]⟩]
def tips : Fin 6 → Fin 12 := ![3, 4, 5, 6, 7, 8]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[3, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[3, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[3, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[3, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[4, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[4, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[4, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[4, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[5, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[5, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[6, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256], [0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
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

def faces : Faces := [1, 2, 4, 8, 9, 10, 12, 16, 17, 20, 32, 33, 64, 65, 128, 129, 256, 257, 512, 513, 514, 1024, 1025, 1026, 2048, 2056, 2064, 2080, 2112, 2176, 2304]
def subdivision : Rows := [4892944, 9437216, 576, 33554544, 0, 0, 0, 67109632, 0, 0, 134219776, 0, 268443648, 0, 536903680, 0, 1073872896, 0, 1572864, 0, 0, 12582912, 0, 0, 2113929216, 0, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[9, 2112, 65, 2176, 33, 10, 2304, 514, 20, 12], [⟨7,9,true⟩, ⟨9,2,false⟩, ⟨2,6,true⟩, ⟨6,3,false⟩, ⟨10,11,true⟩, ⟨11,0,false⟩, ⟨14,29,true⟩, ⟨16,30,true⟩, ⟨18,20,true⟩, ⟨20,1,false⟩, ⟨1,5,true⟩, ⟨5,3,false⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨0,13,true⟩, ⟨13,12,false⟩, ⟨12,28,true⟩, ⟨28,24,false⟩, ⟨29,24,false⟩, ⟨24,30,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1026, 1025, 2080, 257, 2064, 17, 2056, 12, 513, 129], [⟨1,23,true⟩, ⟨2,6,true⟩, ⟨6,3,false⟩, ⟨3,25,true⟩, ⟨10,27,true⟩, ⟨14,15,true⟩, ⟨15,0,false⟩, ⟨16,17,true⟩, ⟨17,0,false⟩, ⟨18,19,true⟩, ⟨19,0,false⟩, ⟨23,21,false⟩, ⟨21,22,true⟩, ⟨22,0,false⟩, ⟨0,8,true⟩, ⟨8,7,false⟩, ⟨7,26,true⟩, ⟨25,24,false⟩, ⟨26,24,false⟩, ⟨24,27,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q056

namespace Q057

def coreRows : Rows := [2040, 1544, 56, 0, 0, 0, 0, 0, 0, 0, 0, 504]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 4, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 4, 3, 4, 5, 6, 7, 8, 9, 0, 11], [4, 4, 4, 3, 4, 5, 6, 7, 8, 9, 4, 11], [11, 11, 11, 3, 11, 5, 6, 7, 8, 9, 11, 11], [3, 3, 3, 3, 3, 5, 6, 7, 8, 9, 3, 3], [0, 0, 0, 0, 0, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 2, 5, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 9, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 9, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 5, 3, 4, 5, 6, 7, 8, 0, 10, 11], [5, 5, 5, 3, 4, 5, 6, 7, 8, 5, 10, 11], [11, 11, 11, 3, 4, 11, 6, 7, 8, 11, 10, 11], [3, 3, 3, 3, 4, 3, 6, 7, 8, 3, 10, 3], [0, 0, 0, 0, 4, 0, 6, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 6, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 11, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 3, 7, 8, 9, 10, 3], [0, 1, 2, 0, 4, 5, 0, 7, 8, 9, 10, 0]]⟩,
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

def faces : Faces := [1, 2, 4, 8, 9, 10, 12, 16, 17, 20, 32, 33, 36, 64, 65, 128, 129, 256, 257, 512, 513, 514, 1024, 1025, 1026, 2048, 2056, 2064, 2080, 2112, 2176, 2304]
def subdivision : Rows := [9783568, 18874400, 4672, 67108976, 0, 0, 0, 134218496, 0, 0, 268441600, 0, 0, 536887296, 0, 1073807360, 0, 2147745792, 0, 3145728, 0, 0, 25165824, 0, 0, 4227858432, 0, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[36, 2056, 2064, 2304, 33, 514, 10, 12, 65], [⟨7,27,true⟩, ⟨13,14,true⟩, ⟨14,0,false⟩, ⟨0,11,true⟩, ⟨11,10,false⟩, ⟨10,12,true⟩, ⟨12,2,false⟩, ⟨2,6,true⟩, ⟨6,3,false⟩, ⟨17,31,true⟩, ⟨19,21,true⟩, ⟨21,1,false⟩, ⟨1,5,true⟩, ⟨5,3,false⟩, ⟨3,26,true⟩, ⟨26,25,false⟩, ⟨27,25,false⟩, ⟨25,31,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1026, 9, 1025, 2080, 2176, 2112, 513, 17, 129, 257, 20], [⟨1,24,true⟩, ⟨2,9,true⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨9,7,false⟩, ⟨7,8,true⟩, ⟨8,0,false⟩, ⟨10,28,true⟩, ⟨13,29,true⟩, ⟨17,18,true⟩, ⟨18,0,false⟩, ⟨19,20,true⟩, ⟨20,0,false⟩, ⟨24,22,false⟩, ⟨22,23,true⟩, ⟨23,0,false⟩, ⟨0,16,true⟩, ⟨16,15,false⟩, ⟨15,30,true⟩, ⟨28,25,false⟩, ⟨29,25,false⟩, ⟨25,30,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q057

namespace Q058

def coreRows : Rows := [2040, 1544, 120, 0, 0, 0, 0, 0, 0, 0, 0, 504]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 4, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 4, 3, 4, 5, 6, 7, 8, 9, 0, 11], [4, 4, 4, 3, 4, 5, 6, 7, 8, 9, 4, 11], [11, 11, 11, 3, 11, 5, 6, 7, 8, 9, 11, 11], [3, 3, 3, 3, 3, 5, 6, 7, 8, 9, 3, 3], [0, 0, 0, 0, 0, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 2, 5, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 9, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 9, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 5, 3, 4, 5, 6, 7, 8, 0, 10, 11], [5, 5, 5, 3, 4, 5, 6, 7, 8, 5, 10, 11], [11, 11, 11, 3, 4, 11, 6, 7, 8, 11, 10, 11], [3, 3, 3, 3, 4, 3, 6, 7, 8, 3, 10, 3], [0, 0, 0, 0, 4, 0, 6, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 2, 6, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 1, 6, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 11, 3, 4, 5, 11, 7, 8, 9, 10, 11], [3, 1, 3, 3, 4, 5, 3, 7, 8, 9, 10, 3], [0, 1, 0, 0, 4, 5, 0, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 3, 8, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 0, 8, 9, 10, 0]]⟩,
  ⟨[0, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 3, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 7, 0, 9, 10, 0]]⟩]
def tips : Fin 6 → Fin 12 := ![3, 4, 5, 6, 7, 8]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 4]⟩, ⟨[0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 5]⟩, ⟨[0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[3, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[3, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 5]⟩, ⟨[0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[4, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[4, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[5, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[6, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256], [0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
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

def faces : Faces := [1, 2, 4, 8, 9, 10, 12, 16, 17, 20, 32, 33, 36, 64, 65, 68, 128, 129, 256, 257, 512, 513, 514, 1024, 1025, 1026, 2048, 2056, 2064, 2080, 2112, 2176, 2304]
def subdivision : Rows := [19548432, 37748768, 37440, 134217840, 0, 0, 0, 268436224, 0, 0, 536877056, 0, 0, 1073790976, 0, 0, 2147614720, 0, 4295491584, 0, 6291456, 0, 0, 50331648, 0, 0, 8455716864, 0, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[36, 20, 257, 1026, 2112, 17, 2056, 513, 68, 129, 10], [⟨10,12,true⟩, ⟨12,2,false⟩, ⟨16,17,true⟩, ⟨17,0,false⟩, ⟨18,19,true⟩, ⟨19,0,false⟩, ⟨20,21,true⟩, ⟨21,0,false⟩, ⟨0,8,true⟩, ⟨8,7,false⟩, ⟨7,9,true⟩, ⟨9,2,false⟩, ⟨2,15,true⟩, ⟨15,13,false⟩, ⟨13,30,true⟩, ⟨23,25,true⟩, ⟨25,1,false⟩, ⟨1,5,true⟩, ⟨5,3,false⟩, ⟨3,27,true⟩, ⟨27,26,false⟩, ⟨26,30,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[10, 2176, 2080, 2064, 65, 33, 9, 1025, 514, 12, 2304], [⟨2,6,true⟩, ⟨6,3,false⟩, ⟨7,28,true⟩, ⟨13,14,true⟩, ⟨14,0,false⟩, ⟨16,31,true⟩, ⟨18,32,true⟩, ⟨20,22,true⟩, ⟨22,1,false⟩, ⟨1,5,true⟩, ⟨5,3,false⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨23,24,true⟩, ⟨24,0,false⟩, ⟨0,11,true⟩, ⟨11,10,false⟩, ⟨10,29,true⟩, ⟨28,26,false⟩, ⟨29,26,false⟩, ⟨31,26,false⟩, ⟨26,32,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q058

namespace Q059

def coreRows : Rows := [2040, 1568, 24, 0, 0, 0, 0, 0, 0, 0, 0, 504]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 3, 3, 4, 5, 6, 7, 8, 9, 0, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 3, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 11, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 3, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 2, 4, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 9, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 9, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 4, 3, 4, 5, 6, 7, 8, 0, 10, 11], [4, 4, 4, 3, 4, 5, 6, 7, 8, 4, 10, 11], [11, 11, 11, 3, 11, 5, 6, 7, 8, 11, 10, 11], [3, 3, 3, 3, 3, 5, 6, 7, 8, 3, 10, 3], [0, 0, 0, 0, 0, 5, 6, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 1, 5, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 4, 11, 6, 7, 8, 9, 10, 11], [3, 3, 2, 3, 4, 3, 6, 7, 8, 9, 10, 3], [0, 0, 2, 0, 4, 0, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 6, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 11, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 3, 7, 8, 9, 10, 3], [0, 1, 2, 0, 4, 5, 0, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 3, 8, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 0, 8, 9, 10, 0]]⟩,
  ⟨[0, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 7, 11, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 3, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 7, 0, 9, 10, 0]]⟩]
def tips : Fin 6 → Fin 12 := ![3, 4, 5, 6, 7, 8]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[3, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[3, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[3, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[3, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[4, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[4, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[4, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[4, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[5, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[5, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[6, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256], [0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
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

def faces : Faces := [1, 2, 4, 8, 9, 12, 16, 17, 20, 32, 33, 34, 64, 65, 128, 129, 256, 257, 512, 513, 514, 1024, 1025, 1026, 2048, 2056, 2064, 2080, 2112, 2176, 2304]
def subdivision : Rows := [4891792, 9439232, 288, 33554480, 0, 0, 67109248, 0, 0, 134220800, 0, 0, 268443648, 0, 536903680, 0, 1073872896, 0, 1572864, 0, 0, 12582912, 0, 0, 2113929216, 0, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[9, 2112, 65, 2176, 34, 12, 2304, 514, 33], [⟨2,5,true⟩, ⟨5,3,false⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨14,29,true⟩, ⟨16,30,true⟩, ⟨18,20,true⟩, ⟨20,1,false⟩, ⟨1,11,true⟩, ⟨11,9,false⟩, ⟨9,10,true⟩, ⟨10,0,false⟩, ⟨0,13,true⟩, ⟨13,12,false⟩, ⟨12,28,true⟩, ⟨28,24,false⟩, ⟨29,24,false⟩, ⟨24,30,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1026, 1025, 2080, 257, 2064, 20, 2056, 17, 513, 129], [⟨1,23,true⟩, ⟨2,8,true⟩, ⟨3,25,true⟩, ⟨8,6,false⟩, ⟨9,27,true⟩, ⟨14,15,true⟩, ⟨15,0,false⟩, ⟨16,17,true⟩, ⟨17,0,false⟩, ⟨18,19,true⟩, ⟨19,0,false⟩, ⟨23,21,false⟩, ⟨21,22,true⟩, ⟨22,0,false⟩, ⟨0,7,true⟩, ⟨7,6,false⟩, ⟨6,26,true⟩, ⟨25,24,false⟩, ⟨26,24,false⟩, ⟨24,27,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q059

end ThirteenShallowEightLowerTargets.LowerCores
