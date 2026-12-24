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

namespace Q004

def coreRows : Rows := [516, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 484]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 2, 11], [11, 11, 11, 3, 4, 5, 6, 7, 8, 9, 11, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 2, 2], [0, 0, 0, 3, 4, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 3, 8, 9, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 8, 1, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 8, 1, 3, 11], [1, 1, 2, 1, 4, 5, 6, 7, 8, 1, 1, 11], [8, 8, 2, 8, 4, 5, 6, 7, 8, 8, 8, 11], [11, 11, 2, 11, 4, 5, 6, 7, 11, 11, 11, 11], [2, 2, 2, 2, 4, 5, 6, 7, 2, 2, 2, 2], [0, 0, 0, 0, 4, 5, 6, 7, 0, 0, 0, 0]]⟩,
  ⟨[1, 4, 7, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 4, 11], [0, 1, 2, 3, 1, 5, 6, 7, 8, 9, 1, 11], [0, 7, 2, 3, 7, 5, 6, 7, 8, 9, 7, 11], [0, 11, 2, 3, 11, 5, 6, 11, 8, 9, 11, 11], [0, 2, 2, 3, 2, 5, 6, 2, 8, 9, 2, 2], [0, 0, 0, 3, 0, 5, 6, 0, 8, 9, 0, 0]]⟩,
  ⟨[1, 5, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 11, 2, 3, 4, 11, 6, 7, 8, 9, 10, 11], [0, 2, 2, 3, 4, 2, 6, 7, 8, 9, 10, 2], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[1, 6, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 11, 2, 3, 4, 5, 11, 7, 8, 9, 10, 11], [0, 2, 2, 3, 4, 5, 2, 7, 8, 9, 10, 2], [0, 0, 0, 3, 4, 5, 0, 7, 8, 9, 10, 0]]⟩]
def tips : Fin 5 → Fin 12 := ![2, 5, 6, 7, 8]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[2, 1, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[2, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[2, 1, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[2, 1, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[5, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 1, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[5, 1, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 1, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[6, 1, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 1, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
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

def faces : Faces := [1, 2, 4, 5, 6, 8, 10, 16, 18, 32, 34, 64, 66, 128, 130, 256, 258, 512, 513, 514, 1024, 1028, 1032, 1040, 2048, 2052, 2080, 2112, 2176, 2304]
def subdivision : Rows := [262152, 611664, 35651608, 0, 0, 4194368, 0, 8388864, 0, 67109888, 0, 134221824, 0, 268451840, 0, 536936448, 0, 786432, 0, 0, 14680064, 0, 0, 0, 1040187392, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[5, 2112, 130, 2176, 2080, 18, 2304, 1028, 6], [⟨0,3,true⟩, ⟨3,2,false⟩, ⟨7,8,true⟩, ⟨8,1,false⟩, ⟨9,26,true⟩, ⟨11,27,true⟩, ⟨15,29,true⟩, ⟨20,21,true⟩, ⟨21,2,false⟩, ⟨2,4,true⟩, ⟨4,1,false⟩, ⟨1,14,true⟩, ⟨14,13,false⟩, ⟨13,28,true⟩, ⟨26,24,false⟩, ⟨27,24,false⟩, ⟨28,24,false⟩, ⟨24,29,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1040, 1032, 10, 513, 66, 2052, 514, 258, 34, 5], [⟨7,23,true⟩, ⟨9,10,true⟩, ⟨10,1,false⟩, ⟨11,12,true⟩, ⟨12,1,false⟩, ⟨15,16,true⟩, ⟨16,1,false⟩, ⟨23,20,false⟩, ⟨20,22,true⟩, ⟨22,5,false⟩, ⟨5,6,true⟩, ⟨6,1,false⟩, ⟨1,19,true⟩, ⟨19,17,false⟩, ⟨17,18,true⟩, ⟨18,0,false⟩, ⟨0,3,true⟩, ⟨3,2,false⟩, ⟨2,25,true⟩, ⟨24,25,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q004

namespace Q005

def coreRows : Rows := [520, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 484]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 9, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 8, 1, 10, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 2, 10, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 2, 2, 11], [11, 11, 11, 3, 4, 5, 6, 7, 8, 11, 11, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 2, 2, 2], [1, 1, 1, 3, 4, 5, 6, 7, 8, 1, 1, 1], [3, 3, 3, 3, 4, 5, 6, 7, 8, 3, 3, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 0, 0, 0]]⟩,
  ⟨[0, 1, 3, 8, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 3, 11], [1, 1, 2, 1, 4, 5, 6, 7, 8, 9, 1, 11], [8, 8, 2, 8, 4, 5, 6, 7, 8, 9, 8, 11], [11, 11, 2, 11, 4, 5, 6, 7, 11, 9, 11, 11], [2, 2, 2, 2, 4, 5, 6, 7, 2, 9, 2, 2], [1, 1, 1, 1, 4, 5, 6, 7, 1, 9, 1, 1], [3, 3, 3, 3, 4, 5, 6, 7, 3, 9, 3, 3], [0, 0, 0, 0, 4, 5, 6, 7, 0, 9, 0, 0]]⟩,
  ⟨[1, 4, 7, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 4, 11], [0, 1, 2, 3, 1, 5, 6, 7, 8, 9, 1, 11], [0, 7, 2, 3, 7, 5, 6, 7, 8, 9, 7, 11], [0, 11, 2, 3, 11, 5, 6, 11, 8, 9, 11, 11], [0, 2, 2, 3, 2, 5, 6, 2, 8, 9, 2, 2], [0, 1, 1, 3, 1, 5, 6, 1, 8, 9, 1, 1], [0, 3, 3, 3, 3, 5, 6, 3, 8, 9, 3, 3], [0, 0, 0, 0, 0, 5, 6, 0, 8, 9, 0, 0]]⟩,
  ⟨[1, 5, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 11, 2, 3, 4, 11, 6, 7, 8, 9, 10, 11], [0, 2, 2, 3, 4, 2, 6, 7, 8, 9, 10, 2], [0, 1, 1, 3, 4, 1, 6, 7, 8, 9, 10, 1], [0, 3, 3, 3, 4, 3, 6, 7, 8, 9, 10, 3], [0, 0, 0, 0, 4, 0, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[1, 6, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 11, 2, 3, 4, 5, 11, 7, 8, 9, 10, 11], [0, 2, 2, 3, 4, 5, 2, 7, 8, 9, 10, 2], [0, 1, 1, 3, 4, 5, 1, 7, 8, 9, 10, 1], [0, 3, 3, 3, 4, 5, 3, 7, 8, 9, 10, 3], [0, 0, 0, 0, 4, 5, 0, 7, 8, 9, 10, 0]]⟩]
def tips : Fin 5 → Fin 12 := ![2, 5, 6, 7, 8]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[2, 1, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[2, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[2, 1, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[2, 1, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[5, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 1, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[5, 1, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 1, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[6, 1, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 1, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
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

def faces : Faces := [1, 2, 4, 6, 8, 9, 10, 16, 18, 32, 34, 64, 66, 128, 130, 256, 258, 512, 513, 514, 1024, 1028, 1032, 1040, 2048, 2052, 2080, 2112, 2176, 2304]
def subdivision : Rows := [262176, 611656, 35651592, 0, 4194400, 0, 0, 8388864, 0, 67109888, 0, 134221824, 0, 268451840, 0, 536936448, 0, 786432, 0, 0, 14680064, 0, 0, 0, 1040187392, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[6, 2112, 130, 2176, 2080, 18, 2304, 1028, 9, 10], [⟨0,5,true⟩, ⟨5,4,false⟩, ⟨4,6,true⟩, ⟨6,1,false⟩, ⟨7,8,true⟩, ⟨8,1,false⟩, ⟨9,26,true⟩, ⟨11,27,true⟩, ⟨15,29,true⟩, ⟨20,21,true⟩, ⟨21,2,false⟩, ⟨2,3,true⟩, ⟨3,1,false⟩, ⟨1,14,true⟩, ⟨14,13,false⟩, ⟨13,28,true⟩, ⟨26,24,false⟩, ⟨27,24,false⟩, ⟨28,24,false⟩, ⟨24,29,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1040, 1032, 10, 513, 66, 2052, 514, 258, 34, 6], [⟨0,18,true⟩, ⟨7,23,true⟩, ⟨9,10,true⟩, ⟨10,1,false⟩, ⟨11,12,true⟩, ⟨12,1,false⟩, ⟨15,16,true⟩, ⟨16,1,false⟩, ⟨18,17,false⟩, ⟨17,19,true⟩, ⟨19,1,false⟩, ⟨23,20,false⟩, ⟨20,22,true⟩, ⟨22,4,false⟩, ⟨4,6,true⟩, ⟨6,1,false⟩, ⟨1,3,true⟩, ⟨3,2,false⟩, ⟨2,25,true⟩, ⟨24,25,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q005

namespace Q006

def coreRows : Rows := [544, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 484]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 9, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 8, 1, 10, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 2, 10, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 2, 2, 11], [11, 11, 11, 3, 4, 5, 6, 7, 8, 11, 11, 11], [5, 5, 5, 3, 4, 5, 6, 7, 8, 5, 5, 5], [0, 0, 0, 3, 4, 0, 6, 7, 8, 0, 0, 0]]⟩,
  ⟨[1, 3, 8, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 3, 11], [0, 1, 2, 1, 4, 5, 6, 7, 8, 9, 1, 11], [0, 8, 2, 8, 4, 5, 6, 7, 8, 9, 8, 11], [0, 11, 2, 11, 4, 5, 6, 7, 11, 9, 11, 11], [0, 5, 2, 5, 4, 5, 6, 7, 5, 9, 5, 5], [0, 0, 2, 0, 4, 0, 6, 7, 0, 9, 0, 0]]⟩,
  ⟨[1, 4, 7, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 4, 11], [0, 1, 2, 3, 1, 5, 6, 7, 8, 9, 1, 11], [0, 7, 2, 3, 7, 5, 6, 7, 8, 9, 7, 11], [0, 11, 2, 3, 11, 5, 6, 11, 8, 9, 11, 11], [0, 5, 2, 3, 5, 5, 6, 5, 8, 9, 5, 5], [0, 0, 2, 3, 0, 0, 6, 0, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 5, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 4, 11, 6, 7, 8, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 5], [0, 0, 2, 3, 4, 0, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[1, 6, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 11, 2, 3, 4, 5, 11, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 5, 7, 8, 9, 10, 5], [0, 0, 2, 3, 4, 0, 0, 7, 8, 9, 10, 0]]⟩]
def tips : Fin 5 → Fin 12 := ![2, 5, 6, 7, 8]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[2, 1, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[2, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[2, 1, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[2, 1, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[5, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 1, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[5, 1, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 1, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[6, 1, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 1, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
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

def faces : Faces := [1, 2, 4, 6, 8, 10, 16, 18, 32, 33, 34, 64, 66, 128, 130, 256, 258, 512, 513, 514, 1024, 1028, 1032, 1040, 2048, 2052, 2080, 2112, 2176, 2304]
def subdivision : Rows := [262656, 611496, 35651592, 0, 4194336, 0, 8388736, 0, 67110400, 0, 0, 134221824, 0, 268451840, 0, 536936448, 0, 786432, 0, 0, 14680064, 0, 0, 0, 1040187392, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[10, 1040, 1028, 66, 2080, 6, 2112, 130, 258, 514], [⟨4,5,true⟩, ⟨5,1,false⟩, ⟨6,23,true⟩, ⟨8,26,true⟩, ⟨13,14,true⟩, ⟨14,1,false⟩, ⟨15,16,true⟩, ⟨16,1,false⟩, ⟨17,19,true⟩, ⟨19,1,false⟩, ⟨23,20,false⟩, ⟨20,21,true⟩, ⟨21,2,false⟩, ⟨2,3,true⟩, ⟨3,1,false⟩, ⟨1,12,true⟩, ⟨12,11,false⟩, ⟨11,27,true⟩, ⟨26,24,false⟩, ⟨24,27,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1032, 34, 33, 18, 2304, 2176, 513, 2052, 6, 10], [⟨6,7,true⟩, ⟨7,1,false⟩, ⟨13,28,true⟩, ⟨15,29,true⟩, ⟨17,18,true⟩, ⟨18,0,false⟩, ⟨0,9,true⟩, ⟨9,8,false⟩, ⟨8,10,true⟩, ⟨10,1,false⟩, ⟨20,22,true⟩, ⟨22,4,false⟩, ⟨4,5,true⟩, ⟨5,1,false⟩, ⟨1,3,true⟩, ⟨3,2,false⟩, ⟨2,25,true⟩, ⟨25,24,false⟩, ⟨28,24,false⟩, ⟨24,29,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q006

namespace Q007

def coreRows : Rows := [1920, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1148]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 11, 11, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 5, 6, 7, 8, 9, 11, 11], [10, 10, 10, 3, 4, 5, 6, 7, 8, 9, 10, 10], [0, 0, 0, 3, 4, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 3, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 8, 1, 10, 11], [3, 3, 2, 3, 4, 5, 6, 7, 8, 3, 10, 11], [11, 11, 2, 11, 4, 5, 6, 7, 8, 11, 10, 11], [10, 10, 2, 10, 4, 5, 6, 7, 8, 10, 10, 10], [0, 0, 2, 0, 4, 5, 6, 7, 8, 0, 0, 0]]⟩,
  ⟨[0, 1, 4, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 1, 9, 10, 11], [4, 4, 2, 3, 4, 5, 6, 7, 4, 9, 10, 11], [11, 11, 2, 3, 11, 5, 6, 7, 11, 9, 10, 11], [10, 10, 2, 3, 10, 5, 6, 7, 10, 9, 10, 10], [0, 0, 2, 3, 0, 5, 6, 7, 0, 9, 0, 0]]⟩,
  ⟨[0, 1, 5, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 1, 8, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 5, 8, 9, 10, 11], [11, 11, 2, 3, 4, 11, 6, 11, 8, 9, 10, 11], [10, 10, 2, 3, 4, 10, 6, 10, 8, 9, 10, 10], [0, 0, 2, 3, 4, 0, 6, 0, 8, 9, 0, 0]]⟩,
  ⟨[1, 6, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 11, 2, 3, 4, 5, 11, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 10, 7, 8, 9, 10, 10], [0, 0, 2, 3, 4, 5, 0, 7, 8, 9, 0, 0]]⟩]
def tips : Fin 5 → Fin 12 := ![2, 3, 4, 5, 6]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8],11,[2, 1, 3]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16],11,[2, 1, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[2, 1, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[2, 1, 6]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16],11,[3, 1, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[3, 1, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[3, 1, 6]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[4, 1, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[4, 1, 6]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[5, 1, 6]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64]]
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

def faces : Faces := [1, 2, 4, 6, 8, 10, 16, 18, 32, 34, 64, 66, 128, 129, 130, 256, 257, 258, 512, 513, 514, 1024, 1025, 2048, 2052, 2056, 2064, 2080, 2112, 3072]
def subdivision : Rows := [4792320, 1198760, 16777224, 0, 33554464, 0, 67108992, 0, 134218240, 0, 268437504, 0, 24576, 0, 0, 196608, 0, 0, 1572864, 0, 0, 541065216, 0, 1056964608, 0, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[6, 2080, 130, 2112, 129, 2064, 3072, 514, 10, 18], [⟨0,13,true⟩, ⟨2,3,true⟩, ⟨3,1,false⟩, ⟨4,5,true⟩, ⟨5,1,false⟩, ⟨8,27,true⟩, ⟨10,28,true⟩, ⟨13,12,false⟩, ⟨12,14,true⟩, ⟨14,1,false⟩, ⟨18,20,true⟩, ⟨20,1,false⟩, ⟨1,7,true⟩, ⟨7,6,false⟩, ⟨6,26,true⟩, ⟨21,29,true⟩, ⟨26,23,false⟩, ⟨27,23,false⟩, ⟨28,23,false⟩, ⟨23,29,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[2052, 1025, 18, 258, 2056, 34, 513, 257, 66, 6], [⟨4,25,true⟩, ⟨6,7,true⟩, ⟨7,1,false⟩, ⟨8,9,true⟩, ⟨9,1,false⟩, ⟨10,11,true⟩, ⟨11,1,false⟩, ⟨18,19,true⟩, ⟨19,0,false⟩, ⟨21,22,true⟩, ⟨22,0,false⟩, ⟨0,16,true⟩, ⟨16,15,false⟩, ⟨15,17,true⟩, ⟨17,1,false⟩, ⟨1,3,true⟩, ⟨3,2,false⟩, ⟨2,24,true⟩, ⟨24,23,false⟩, ⟨23,25,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q007

end ThirteenShallowEightLowerTargets.LowerCores
