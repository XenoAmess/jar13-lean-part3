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

namespace Q028

def coreRows : Rows := [2040, 1632, 56, 0, 0, 0, 0, 0, 0, 0, 0, 472]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 3, 3, 4, 5, 6, 7, 8, 9, 0, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 3, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 11, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 3, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 2, 4, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 9, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 9, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 4, 3, 4, 5, 6, 7, 8, 0, 10, 11], [4, 4, 4, 3, 4, 5, 6, 7, 8, 4, 10, 11], [11, 11, 11, 3, 11, 5, 6, 7, 8, 11, 10, 11], [3, 3, 3, 3, 3, 5, 6, 7, 8, 3, 10, 3], [0, 0, 0, 0, 0, 5, 6, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 1, 2, 5, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 10, 11], [8, 8, 8, 3, 4, 8, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 11, 6, 7, 11, 9, 10, 11], [3, 3, 3, 3, 4, 3, 6, 7, 3, 9, 10, 3], [0, 0, 0, 0, 4, 0, 6, 7, 0, 9, 10, 0]]⟩,
  ⟨[0, 1, 6, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 4, 5, 11, 7, 8, 9, 10, 11], [3, 3, 2, 3, 4, 5, 3, 7, 8, 9, 10, 3], [0, 0, 2, 0, 4, 5, 0, 7, 8, 9, 10, 0]]⟩,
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

def faces : Faces := [1, 2, 4, 8, 9, 12, 16, 17, 20, 32, 33, 34, 36, 64, 65, 66, 128, 129, 256, 257, 512, 513, 514, 1024, 1025, 1026, 2048, 2056, 2064, 2112, 2176, 2304]
def subdivision : Rows := [19547280, 37783552, 4384, 134217776, 0, 0, 268435840, 0, 0, 7168, 0, 0, 0, 536920064, 0, 0, 1073872896, 0, 2148007936, 0, 6291456, 0, 0, 50331648, 0, 0, 4160749568, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[36, 1026, 2056, 2304, 34, 513, 12, 17, 65, 33], [⟨6,7,true⟩, ⟨7,0,false⟩, ⟨13,14,true⟩, ⟨14,0,false⟩, ⟨18,31,true⟩, ⟨20,21,true⟩, ⟨21,0,false⟩, ⟨0,10,true⟩, ⟨10,9,false⟩, ⟨23,25,true⟩, ⟨25,1,false⟩, ⟨1,11,true⟩, ⟨11,9,false⟩, ⟨9,12,true⟩, ⟨12,2,false⟩, ⟨2,5,true⟩, ⟨5,3,false⟩, ⟨3,27,true⟩, ⟨27,26,false⟩, ⟨26,31,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1025, 9, 514, 2064, 2176, 2112, 257, 20, 66, 129], [⟨2,8,true⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨8,6,false⟩, ⟨6,28,true⟩, ⟨18,19,true⟩, ⟨19,0,false⟩, ⟨20,22,true⟩, ⟨22,1,false⟩, ⟨1,15,true⟩, ⟨15,13,false⟩, ⟨13,29,true⟩, ⟨23,24,true⟩, ⟨24,0,false⟩, ⟨0,17,true⟩, ⟨17,16,false⟩, ⟨16,30,true⟩, ⟨28,26,false⟩, ⟨29,26,false⟩, ⟨26,30,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q028

namespace Q029

def coreRows : Rows := [2040, 1800, 24, 0, 0, 0, 0, 0, 0, 0, 0, 248]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 4, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 10, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 4, 3, 4, 5, 6, 7, 8, 9, 0, 11], [4, 4, 4, 3, 4, 5, 6, 7, 8, 9, 4, 11], [11, 11, 11, 3, 11, 5, 6, 7, 8, 9, 11, 11], [3, 3, 3, 3, 3, 5, 6, 7, 8, 9, 3, 3], [0, 0, 0, 0, 0, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 5, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 9, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 5, 10, 11], [11, 11, 2, 3, 4, 11, 6, 7, 8, 11, 10, 11], [3, 3, 2, 3, 4, 3, 6, 7, 8, 3, 10, 3], [0, 0, 2, 0, 4, 0, 6, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 1, 6, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 8, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11], [6, 6, 2, 3, 4, 5, 6, 7, 6, 9, 10, 11], [11, 11, 2, 3, 4, 5, 11, 7, 11, 9, 10, 11], [3, 3, 2, 3, 4, 5, 3, 7, 3, 9, 10, 3], [0, 0, 2, 0, 4, 5, 0, 7, 0, 9, 10, 0]]⟩,
  ⟨[0, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 3, 8, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 0, 8, 9, 10, 0]]⟩]
def tips : Fin 5 → Fin 12 := ![3, 4, 5, 6, 7]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[3, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[3, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[3, 0, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[4, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[4, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[4, 0, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[5, 0, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 0, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 0, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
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

def faces : Faces := [1, 2, 4, 8, 9, 10, 12, 16, 17, 20, 32, 33, 64, 65, 128, 129, 256, 257, 258, 512, 513, 514, 1024, 1025, 1026, 2048, 2056, 2064, 2080, 2112, 2176]
def subdivision : Rows := [9611536, 19136544, 576, 67108976, 0, 0, 0, 134218496, 0, 0, 268437504, 0, 536879104, 0, 1073774592, 0, 393216, 0, 0, 3145728, 0, 0, 25165824, 0, 0, 2080374784, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[9, 2080, 65, 2112, 10, 2176, 1026, 513, 20, 12], [⟨7,9,true⟩, ⟨9,2,false⟩, ⟨2,6,true⟩, ⟨6,3,false⟩, ⟨10,28,true⟩, ⟨14,30,true⟩, ⟨19,20,true⟩, ⟨20,0,false⟩, ⟨22,24,true⟩, ⟨24,1,false⟩, ⟨1,5,true⟩, ⟨5,3,false⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨0,13,true⟩, ⟨13,12,false⟩, ⟨12,29,true⟩, ⟨28,25,false⟩, ⟨29,25,false⟩, ⟨25,30,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1025, 514, 2064, 257, 33, 2056, 17, 12, 258, 129], [⟨2,6,true⟩, ⟨6,3,false⟩, ⟨3,26,true⟩, ⟨10,11,true⟩, ⟨11,0,false⟩, ⟨14,15,true⟩, ⟨15,0,false⟩, ⟨19,21,true⟩, ⟨21,1,false⟩, ⟨1,18,true⟩, ⟨18,16,false⟩, ⟨16,17,true⟩, ⟨17,0,false⟩, ⟨22,23,true⟩, ⟨23,0,false⟩, ⟨0,8,true⟩, ⟨8,7,false⟩, ⟨7,27,true⟩, ⟨26,25,false⟩, ⟨25,27,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q029

namespace Q030

def coreRows : Rows := [20, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1008]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 9, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 2, 11], [1, 1, 1, 3, 4, 5, 6, 7, 8, 9, 1, 11], [9, 9, 9, 3, 4, 5, 6, 7, 8, 9, 9, 11], [11, 11, 11, 3, 4, 5, 6, 7, 8, 11, 11, 11], [4, 4, 4, 3, 4, 5, 6, 7, 8, 4, 4, 4], [0, 0, 0, 3, 0, 5, 6, 7, 8, 0, 0, 0]]⟩,
  ⟨[1, 3, 8, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 3, 11], [0, 1, 2, 1, 4, 5, 6, 7, 8, 9, 1, 11], [0, 8, 2, 8, 4, 5, 6, 7, 8, 9, 8, 11], [0, 11, 2, 11, 4, 5, 6, 7, 11, 9, 11, 11], [0, 4, 2, 4, 4, 5, 6, 7, 4, 9, 4, 4], [0, 0, 2, 0, 0, 5, 6, 7, 0, 9, 0, 0]]⟩,
  ⟨[0, 1, 4, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 11, 5, 6, 7, 8, 9, 10, 11], [4, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 4], [0, 0, 2, 3, 0, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[1, 5, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 11, 2, 3, 4, 11, 6, 7, 8, 9, 10, 11], [0, 4, 2, 3, 4, 4, 6, 7, 8, 9, 10, 4], [0, 0, 2, 3, 0, 0, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[1, 6, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 11, 2, 3, 4, 5, 11, 7, 8, 9, 10, 11], [0, 4, 2, 3, 4, 5, 4, 7, 8, 9, 10, 4], [0, 0, 2, 3, 0, 5, 0, 7, 8, 9, 10, 0]]⟩,
  ⟨[1, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 11, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [0, 4, 2, 3, 4, 5, 6, 4, 8, 9, 10, 4], [0, 0, 2, 3, 0, 5, 6, 0, 8, 9, 10, 0]]⟩]
def tips : Fin 6 → Fin 12 := ![4, 5, 6, 7, 8, 9]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[4, 1, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[4, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[4, 1, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[4, 1, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[4, 1, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[5, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 1, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[5, 1, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[5, 1, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 1, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[6, 1, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[6, 1, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 1, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[7, 1, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[8, 1, 9]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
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

def faces : Faces := [1, 2, 4, 5, 6, 8, 10, 16, 17, 18, 32, 34, 64, 66, 128, 130, 256, 258, 512, 514, 1024, 1028, 1032, 2048, 2064, 2080, 2112, 2176, 2304, 2560]
def subdivision : Rows := [264, 698960, 2097176, 0, 0, 4194368, 0, 16777984, 0, 0, 33556480, 0, 67117056, 0, 134250496, 0, 268566528, 0, 537395200, 0, 6291456, 0, 0, 1056964608, 0, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[5, 2176, 66, 2304, 34, 2112, 2560, 1028, 6], [⟨0,3,true⟩, ⟨3,2,false⟩, ⟨10,11,true⟩, ⟨11,1,false⟩, ⟨14,27,true⟩, ⟨16,28,true⟩, ⟨18,29,true⟩, ⟨20,21,true⟩, ⟨21,2,false⟩, ⟨2,4,true⟩, ⟨4,1,false⟩, ⟨1,13,true⟩, ⟨13,12,false⟩, ⟨12,26,true⟩, ⟨26,23,false⟩, ⟨27,23,false⟩, ⟨28,23,false⟩, ⟨23,29,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[2064, 1032, 10, 258, 2080, 17, 514, 130, 18], [⟨0,8,true⟩, ⟨8,7,false⟩, ⟨10,25,true⟩, ⟨14,15,true⟩, ⟨15,1,false⟩, ⟨16,17,true⟩, ⟨17,1,false⟩, ⟨18,19,true⟩, ⟨19,1,false⟩, ⟨20,22,true⟩, ⟨22,5,false⟩, ⟨5,6,true⟩, ⟨6,1,false⟩, ⟨1,9,true⟩, ⟨9,7,false⟩, ⟨7,24,true⟩, ⟨24,23,false⟩, ⟨23,25,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q030

namespace Q031

def coreRows : Rows := [56, 2016, 2040, 0, 0, 0, 0, 0, 0, 0, 0]
theorem coreOrder : StrictOrder 11 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 10, 2, 2, 4, 5, 6, 7, 8, 9, 10], [10, 10, 10, 10, 4, 5, 6, 7, 8, 9, 10], [1, 1, 1, 1, 4, 5, 6, 7, 8, 9, 1], [5, 5, 5, 5, 4, 5, 6, 7, 8, 9, 5], [0, 0, 0, 0, 4, 0, 6, 7, 8, 9, 0]]⟩,
  ⟨[0, 1, 2, 4, 9],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 9, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 9, 2, 3, 2, 5, 6, 7, 8, 9, 10], [9, 9, 9, 3, 9, 5, 6, 7, 8, 9, 10], [1, 1, 1, 3, 1, 5, 6, 7, 8, 1, 10], [5, 5, 5, 3, 5, 5, 6, 7, 8, 5, 10], [0, 0, 0, 3, 0, 0, 6, 7, 8, 0, 10]]⟩,
  ⟨[0, 1, 2, 5],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 10]]⟩,
  ⟨[1, 2, 6],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 6, 6, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 1, 3, 4, 5, 1, 7, 8, 9, 10], [0, 5, 5, 3, 4, 5, 5, 7, 8, 9, 10], [0, 0, 0, 3, 4, 0, 0, 7, 8, 9, 10]]⟩,
  ⟨[1, 2, 7],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 7, 7, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 1, 3, 4, 5, 6, 1, 8, 9, 10], [0, 5, 5, 3, 4, 5, 6, 5, 8, 9, 10], [0, 0, 0, 3, 4, 0, 6, 0, 8, 9, 10]]⟩,
  ⟨[1, 2, 8],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 8, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 8, 8, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 1, 3, 4, 5, 6, 7, 1, 9, 10], [0, 5, 5, 3, 4, 5, 6, 7, 5, 9, 10], [0, 0, 0, 3, 4, 0, 6, 7, 0, 9, 10]]⟩]
def tips : Fin 6 → Fin 11 := ![5, 6, 7, 8, 9, 10]
def table : List (CycleWitness 11) := [⟨[],0,[]⟩, ⟨[0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 1, 6]⟩, ⟨[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 1, 7]⟩, ⟨[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 1, 8]⟩, ⟨[0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 1, 9]⟩, ⟨[0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 1, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0],2,[6, 1, 7]⟩, ⟨[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],2,[6, 1, 8]⟩, ⟨[0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0],2,[6, 1, 9]⟩, ⟨[0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0],2,[6, 1, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],2,[7, 1, 8]⟩, ⟨[0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0],2,[7, 1, 9]⟩, ⟨[0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0],2,[7, 1, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0],2,[8, 1, 9]⟩, ⟨[0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0],2,[8, 1, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0],2,[9, 1, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0]]
def entry (i j : Fin 6) : CycleWitness 11 := table[6*i.val+j.val]?.getD ⟨[],0,[]⟩
theorem cocycle_checks : weights.all (fun w => decide (@CocycleRows 11 coreRows w)) = true := by decide +kernel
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

def faces : Faces := [1, 2, 4, 8, 9, 12, 16, 17, 20, 32, 33, 34, 36, 64, 66, 68, 128, 130, 132, 256, 258, 260, 512, 514, 516, 1024, 1026, 1028]
def subdivision : Rows := [1168, 76695552, 153391392, 48, 0, 0, 384, 0, 0, 7168, 0, 0, 0, 49152, 0, 0, 393216, 0, 0, 3145728, 0, 0, 25165824, 0, 0, 201326592, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[9, 130, 36, 1026, 34, 514, 12, 66], [⟨0,4,true⟩, ⟨4,3,false⟩, ⟨3,5,true⟩, ⟨5,2,false⟩, ⟨2,12,true⟩, ⟨12,9,false⟩, ⟨9,11,true⟩, ⟨11,1,false⟩, ⟨13,14,true⟩, ⟨14,1,false⟩, ⟨16,17,true⟩, ⟨17,1,false⟩, ⟨22,23,true⟩, ⟨23,1,false⟩, ⟨1,26,true⟩, ⟨25,26,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[258, 260, 17, 68, 20, 516, 132, 1028, 33], [⟨1,20,true⟩, ⟨9,10,true⟩, ⟨10,0,false⟩, ⟨0,7,true⟩, ⟨7,6,false⟩, ⟨6,8,true⟩, ⟨8,2,false⟩, ⟨13,15,true⟩, ⟨15,2,false⟩, ⟨16,18,true⟩, ⟨18,2,false⟩, ⟨20,19,false⟩, ⟨19,21,true⟩, ⟨21,2,false⟩, ⟨22,24,true⟩, ⟨24,2,false⟩, ⟨2,27,true⟩, ⟨25,27,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q031

end ThirteenShallowEightLowerTargets.LowerCores
