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

namespace Q024

def coreRows : Rows := [2040, 1584, 24, 0, 0, 0, 0, 0, 0, 0, 0, 488]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 3, 3, 4, 5, 6, 7, 8, 9, 0, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 3, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 11, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 3, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 2, 4, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 0, 5, 6, 7, 8, 9, 10, 11], [8, 8, 8, 3, 8, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 11, 5, 6, 7, 11, 9, 10, 11], [3, 3, 3, 3, 3, 5, 6, 7, 3, 9, 10, 3], [0, 0, 0, 0, 0, 5, 6, 7, 0, 9, 10, 0]]⟩,
  ⟨[0, 1, 5, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 4, 11, 6, 7, 8, 9, 10, 11], [3, 3, 2, 3, 4, 3, 6, 7, 8, 9, 10, 3], [0, 0, 2, 0, 4, 0, 6, 7, 8, 9, 10, 0]]⟩,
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

def faces : Faces := [1, 2, 4, 8, 9, 12, 16, 17, 18, 20, 32, 33, 34, 64, 65, 128, 129, 256, 257, 512, 513, 514, 1024, 1025, 1026, 2048, 2056, 2080, 2112, 2176, 2304]
def subdivision : Rows := [9783440, 18878720, 544, 67108912, 0, 0, 896, 0, 0, 0, 134223872, 0, 0, 268451840, 0, 536936448, 0, 1074003968, 0, 3145728, 0, 0, 25165824, 0, 0, 2080374784, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[9, 2112, 34, 2176, 33, 12, 2304, 1026, 513, 20, 65], [⟨6,9,true⟩, ⟨9,2,false⟩, ⟨2,5,true⟩, ⟨5,3,false⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨15,29,true⟩, ⟨17,30,true⟩, ⟨19,20,true⟩, ⟨20,0,false⟩, ⟨22,24,true⟩, ⟨24,1,false⟩, ⟨1,12,true⟩, ⟨12,10,false⟩, ⟨10,11,true⟩, ⟨11,0,false⟩, ⟨0,14,true⟩, ⟨14,13,false⟩, ⟨13,28,true⟩, ⟨28,25,false⟩, ⟨29,25,false⟩, ⟨25,30,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1025, 514, 2080, 129, 2056, 18, 17, 257, 65, 9], [⟨10,27,true⟩, ⟨13,14,true⟩, ⟨14,0,false⟩, ⟨15,16,true⟩, ⟨16,0,false⟩, ⟨17,18,true⟩, ⟨18,0,false⟩, ⟨19,21,true⟩, ⟨21,1,false⟩, ⟨1,8,true⟩, ⟨8,6,false⟩, ⟨6,7,true⟩, ⟨7,0,false⟩, ⟨22,23,true⟩, ⟨23,0,false⟩, ⟨0,4,true⟩, ⟨4,3,false⟩, ⟨3,26,true⟩, ⟨26,25,false⟩, ⟨25,27,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q024

namespace Q025

def coreRows : Rows := [2040, 1592, 24, 0, 0, 0, 0, 0, 0, 0, 0, 480]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 10, 11], [8, 8, 8, 8, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 11, 4, 5, 6, 7, 11, 9, 10, 11], [5, 5, 5, 5, 4, 5, 6, 7, 5, 9, 10, 5], [0, 0, 0, 0, 4, 0, 6, 7, 0, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 4, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 0, 5, 6, 7, 8, 9, 10, 11], [7, 7, 7, 3, 7, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 11, 5, 6, 11, 8, 9, 10, 11], [5, 5, 5, 3, 5, 5, 6, 5, 8, 9, 10, 5], [0, 0, 0, 3, 0, 0, 6, 0, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 5, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 4, 11, 6, 7, 8, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 5], [0, 0, 2, 3, 4, 0, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 6, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 6, 11], [11, 11, 2, 3, 4, 5, 11, 7, 8, 9, 11, 11], [5, 5, 2, 3, 4, 5, 5, 7, 8, 9, 5, 5], [0, 0, 2, 3, 4, 0, 0, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 9],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [9, 9, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11]]⟩]
def tips : Fin 5 → Fin 12 := ![3, 4, 5, 9, 10]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[3, 0, 4]⟩, ⟨[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[3, 0, 5]⟩, ⟨[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[3, 0, 9]⟩, ⟨[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[3, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[4, 0, 5]⟩, ⟨[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[4, 0, 9]⟩, ⟨[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[4, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[5, 0, 9]⟩, ⟨[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[5, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[9, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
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

def faces : Faces := [1, 2, 4, 8, 9, 10, 12, 16, 17, 18, 20, 32, 33, 34, 64, 65, 128, 129, 256, 257, 512, 513, 514, 1024, 1025, 1026, 2048, 2080, 2112, 2176, 2304]
def subdivision : Rows := [19566864, 37757472, 1088, 112, 0, 0, 0, 1792, 0, 0, 0, 134230016, 0, 0, 268468224, 0, 537001984, 0, 1074266112, 0, 6291456, 0, 0, 50331648, 0, 0, 2013265920, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[9, 2112, 33, 2176, 20, 10, 2304, 1025, 257, 18], [⟨2,10,true⟩, ⟨10,7,false⟩, ⟨7,9,true⟩, ⟨9,1,false⟩, ⟨1,5,true⟩, ⟨5,3,false⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨11,12,true⟩, ⟨12,0,false⟩, ⟨14,28,true⟩, ⟨16,29,true⟩, ⟨23,24,true⟩, ⟨24,0,false⟩, ⟨0,19,true⟩, ⟨19,18,false⟩, ⟨18,30,true⟩, ⟨28,26,false⟩, ⟨29,26,false⟩, ⟨26,30,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[514, 513, 2080, 65, 1026, 17, 12, 129, 34, 9], [⟨2,6,true⟩, ⟨6,3,false⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨7,8,true⟩, ⟨8,0,false⟩, ⟨14,15,true⟩, ⟨15,0,false⟩, ⟨16,17,true⟩, ⟨17,0,false⟩, ⟨0,21,true⟩, ⟨21,20,false⟩, ⟨20,22,true⟩, ⟨22,1,false⟩, ⟨23,25,true⟩, ⟨25,1,false⟩, ⟨1,13,true⟩, ⟨13,11,false⟩, ⟨11,27,true⟩, ⟨26,27,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q025

namespace Q026

def coreRows : Rows := [2040, 1592, 56, 0, 0, 0, 0, 0, 0, 0, 0, 456]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 4, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 0, 5, 6, 7, 8, 9, 10, 11], [8, 8, 8, 3, 8, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 11, 5, 6, 7, 11, 9, 10, 11], [3, 3, 3, 3, 3, 5, 6, 7, 3, 9, 10, 3], [0, 0, 0, 0, 0, 5, 6, 7, 0, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 5, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 10, 11], [7, 7, 7, 3, 4, 7, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 11, 6, 11, 8, 9, 10, 11], [3, 3, 3, 3, 4, 3, 6, 3, 8, 9, 10, 3], [0, 0, 0, 0, 4, 0, 6, 0, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 6, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 6, 11], [11, 11, 2, 3, 4, 5, 11, 7, 8, 9, 11, 11], [3, 3, 2, 3, 4, 5, 3, 7, 8, 9, 3, 3], [0, 0, 2, 0, 4, 5, 0, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 9],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [9, 9, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11]]⟩]
def tips : Fin 5 → Fin 12 := ![3, 4, 5, 9, 10]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[3, 0, 4]⟩, ⟨[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[3, 0, 5]⟩, ⟨[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[3, 0, 9]⟩, ⟨[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[3, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[4, 0, 5]⟩, ⟨[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[4, 0, 9]⟩, ⟨[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[4, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[5, 0, 9]⟩, ⟨[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[5, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[9, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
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

def faces : Faces := [1, 2, 4, 8, 9, 10, 12, 16, 17, 18, 20, 32, 33, 34, 36, 64, 65, 128, 129, 256, 257, 512, 513, 514, 1024, 1025, 1026, 2048, 2056, 2112, 2176, 2304]
def subdivision : Rows := [39129360, 75506208, 17472, 268435568, 0, 0, 0, 1792, 0, 0, 0, 28672, 0, 0, 0, 536936448, 0, 1074003968, 0, 2148532224, 0, 12582912, 0, 0, 100663296, 0, 0, 4026531840, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[257, 17, 18, 514, 10, 12, 36, 2056, 1026, 2112], [⟨11,14,true⟩, ⟨14,2,false⟩, ⟨2,6,true⟩, ⟨6,3,false⟩, ⟨15,29,true⟩, ⟨19,20,true⟩, ⟨20,0,false⟩, ⟨0,8,true⟩, ⟨8,7,false⟩, ⟨7,9,true⟩, ⟨9,1,false⟩, ⟨21,23,true⟩, ⟨23,1,false⟩, ⟨24,26,true⟩, ⟨26,1,false⟩, ⟨1,5,true⟩, ⟨5,3,false⟩, ⟨3,28,true⟩, ⟨28,27,false⟩, ⟨27,29,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[2176, 20, 2304, 34, 129, 65, 1025, 33, 9, 513, 12], [⟨1,13,true⟩, ⟨7,10,true⟩, ⟨10,2,false⟩, ⟨2,6,true⟩, ⟨6,3,false⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨13,11,false⟩, ⟨11,12,true⟩, ⟨12,0,false⟩, ⟨15,16,true⟩, ⟨16,0,false⟩, ⟨19,31,true⟩, ⟨21,22,true⟩, ⟨22,0,false⟩, ⟨24,25,true⟩, ⟨25,0,false⟩, ⟨0,18,true⟩, ⟨18,17,false⟩, ⟨17,30,true⟩, ⟨30,27,false⟩, ⟨27,31,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q026

namespace Q027

def coreRows : Rows := [2040, 1608, 120, 0, 0, 0, 0, 0, 0, 0, 0, 440]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 4, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 4, 3, 4, 5, 6, 7, 8, 9, 0, 11], [4, 4, 4, 3, 4, 5, 6, 7, 8, 9, 4, 11], [11, 11, 11, 3, 11, 5, 6, 7, 8, 9, 11, 11], [3, 3, 3, 3, 3, 5, 6, 7, 8, 9, 3, 3], [0, 0, 0, 0, 0, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 2, 5, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 9, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 9, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 5, 3, 4, 5, 6, 7, 8, 0, 10, 11], [5, 5, 5, 3, 4, 5, 6, 7, 8, 5, 10, 11], [11, 11, 11, 3, 4, 11, 6, 7, 8, 11, 10, 11], [3, 3, 3, 3, 4, 3, 6, 7, 8, 3, 10, 3], [0, 0, 0, 0, 4, 0, 6, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 1, 2, 6, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 6, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 5, 0, 7, 8, 9, 10, 11], [8, 8, 8, 3, 4, 5, 8, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 5, 11, 7, 11, 9, 10, 11], [3, 3, 3, 3, 4, 5, 3, 7, 3, 9, 10, 3], [0, 0, 0, 0, 4, 5, 0, 7, 0, 9, 10, 0]]⟩,
  ⟨[0, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 3, 8, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 0, 8, 9, 10, 0]]⟩]
def tips : Fin 5 → Fin 12 := ![3, 4, 5, 7, 8]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 4]⟩, ⟨[0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[3, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[3, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[4, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[4, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[5, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256], [0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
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

def faces : Faces := [1, 2, 4, 8, 9, 10, 12, 16, 17, 20, 32, 33, 36, 64, 65, 66, 68, 128, 129, 256, 257, 512, 513, 514, 1024, 1025, 1026, 2048, 2056, 2064, 2080, 2176, 2304]
def subdivision : Rows := [39078160, 75530272, 70208, 268435568, 0, 0, 0, 536871680, 0, 0, 1073747968, 0, 0, 114688, 0, 0, 0, 2147745792, 0, 4296015872, 0, 12582912, 0, 0, 100663296, 0, 0, 8321499136, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[1025, 17, 20, 2176, 10, 2080, 68, 513, 9, 2056], [⟨1,5,true⟩, ⟨5,3,false⟩, ⟨10,30,true⟩, ⟨13,16,true⟩, ⟨16,2,false⟩, ⟨2,9,true⟩, ⟨9,7,false⟩, ⟨7,8,true⟩, ⟨8,0,false⟩, ⟨17,31,true⟩, ⟨21,22,true⟩, ⟨22,0,false⟩, ⟨24,25,true⟩, ⟨25,0,false⟩, ⟨0,4,true⟩, ⟨4,3,false⟩, ⟨3,28,true⟩, ⟨28,27,false⟩, ⟨30,27,false⟩, ⟨27,31,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[2304, 257, 36, 33, 65, 12, 129, 66, 514, 1026, 2064], [⟨3,6,true⟩, ⟨6,2,false⟩, ⟨2,12,true⟩, ⟨7,29,true⟩, ⟨12,10,false⟩, ⟨10,11,true⟩, ⟨11,0,false⟩, ⟨17,18,true⟩, ⟨18,0,false⟩, ⟨21,23,true⟩, ⟨23,1,false⟩, ⟨24,26,true⟩, ⟨26,1,false⟩, ⟨1,15,true⟩, ⟨15,13,false⟩, ⟨13,14,true⟩, ⟨14,0,false⟩, ⟨0,20,true⟩, ⟨20,19,false⟩, ⟨19,32,true⟩, ⟨29,27,false⟩, ⟨27,32,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q027

end ThirteenShallowEightLowerTargets.LowerCores
