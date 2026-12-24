module

public import ThirteenShallowEightLowerTargetProofSupport
public import FiniteTopologyLSCategoricalPieces
public import FiniteTopologyLSFirstSubdivisionBeatCover

@[expose] public section

namespace ThirteenShallowEightLowerTargets.FourCores

open FiniteTopology Topology
open ThirteenShallowEightSeven (CycleWitness CocycleRows ordinary_lower_of_cycle_bank)

set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Q004

def coreRows : Rows := [772, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 228]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 2, 11], [11, 11, 11, 3, 4, 5, 6, 7, 8, 9, 11, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 2, 2], [0, 0, 0, 3, 4, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 3, 7, 9, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 8, 1, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 8, 1, 3, 11], [1, 1, 2, 1, 4, 5, 6, 7, 8, 1, 1, 11], [7, 7, 2, 7, 4, 5, 6, 7, 8, 7, 7, 11], [11, 11, 2, 11, 4, 5, 6, 11, 8, 11, 11, 11], [2, 2, 2, 2, 4, 5, 6, 2, 8, 2, 2, 2], [0, 0, 0, 0, 4, 5, 6, 0, 8, 0, 0, 0]]⟩,
  ⟨[0, 1, 4, 6, 8, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 1, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 1, 9, 4, 11], [1, 1, 2, 3, 1, 5, 6, 7, 1, 9, 1, 11], [6, 6, 2, 3, 6, 5, 6, 7, 6, 9, 6, 11], [11, 11, 2, 3, 11, 5, 11, 7, 11, 9, 11, 11], [2, 2, 2, 3, 2, 5, 2, 7, 2, 9, 2, 2], [0, 0, 0, 3, 0, 5, 0, 7, 0, 9, 0, 0]]⟩,
  ⟨[1, 5, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 11, 2, 3, 4, 11, 6, 7, 8, 9, 10, 11], [0, 2, 2, 3, 4, 2, 6, 7, 8, 9, 10, 2], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 10, 0]]⟩]
def tips : Fin 4 → Fin 12 := ![2, 5, 6, 7]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[2, 1, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[2, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[2, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[5, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128]]
def entry (i j : Fin 4) : CycleWitness 12 := table[4*i.val+j.val]?.getD ⟨[],0,[]⟩
theorem cocycle_checks : weights.all (fun w => decide (@CocycleRows 12 coreRows w)) = true := by decide +kernel
theorem weights_listed : ∀ i j : Fin 4, i < j → weights.contains (entry i j).weights = true := by decide +kernel
theorem paths_checked : ∀ i j : Fin 4, i < j → (entry i j).PathValid coreOrder (tips i) (tips j) := by decide +kernel
theorem entry_valid : ∀ i j : Fin 4, i < j → (entry i j).Valid coreOrder (tips i) (tips j) := by
  intro i j lt
  exact ⟨of_decide_eq_true (List.all_eq_true.mp cocycle_checks _
    (List.contains_iff_mem.mp (weights_listed i j lt))),paths_checked i j lt⟩

theorem ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder coreOrder)) 4 := by
  refine ⟨checkCategoricalPieces_sound coreOrder (pieces := cover) (by decide +kernel), ?_⟩
  intro c small charts
  have bound := ordinary_lower_of_cycle_bank coreOrder tips entry entry_valid charts
  omega

def faces : Faces := [1, 2, 4, 5, 6, 8, 10, 16, 18, 32, 34, 64, 66, 128, 130, 256, 257, 258, 512, 513, 514, 1024, 1028, 1032, 1040, 2048, 2052, 2080, 2112, 2176]
def subdivision : Rows := [589832, 1201488, 71303192, 0, 0, 8388672, 0, 16777472, 0, 134218752, 0, 268439552, 0, 536887296, 0, 196608, 0, 0, 1572864, 0, 0, 29360128, 0, 0, 0, 1006632960, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[514, 10, 66, 1040, 1028, 258, 2052, 130, 2176], [⟨5,6,true⟩, ⟨6,1,false⟩, ⟨7,24,true⟩, ⟨11,12,true⟩, ⟨12,1,false⟩, ⟨15,17,true⟩, ⟨17,1,false⟩, ⟨18,20,true⟩, ⟨20,1,false⟩, ⟨1,14,true⟩, ⟨14,13,false⟩, ⟨13,29,true⟩, ⟨24,21,false⟩, ⟨21,22,true⟩, ⟨22,2,false⟩, ⟨2,26,true⟩, ⟨26,25,false⟩, ⟨25,29,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[2080, 6, 34, 1032, 5, 257, 18, 513, 2112, 10], [⟨7,8,true⟩, ⟨8,1,false⟩, ⟨11,28,true⟩, ⟨15,16,true⟩, ⟨16,0,false⟩, ⟨18,19,true⟩, ⟨19,0,false⟩, ⟨0,3,true⟩, ⟨3,2,false⟩, ⟨2,4,true⟩, ⟨4,1,false⟩, ⟨21,23,true⟩, ⟨23,5,false⟩, ⟨5,6,true⟩, ⟨6,1,false⟩, ⟨1,10,true⟩, ⟨10,9,false⟩, ⟨9,27,true⟩, ⟨27,25,false⟩, ⟨25,28,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 4 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q004

namespace Q005

def coreRows : Rows := [800, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 228]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 9, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 8, 1, 10, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 2, 10, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 2, 2, 11], [11, 11, 11, 3, 4, 5, 6, 7, 8, 11, 11, 11], [5, 5, 5, 3, 4, 5, 6, 7, 8, 5, 5, 5], [0, 0, 0, 3, 4, 0, 6, 7, 8, 0, 0, 0]]⟩,
  ⟨[0, 1, 3, 7, 8, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 1, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 1, 9, 3, 11], [1, 1, 2, 1, 4, 5, 6, 7, 1, 9, 1, 11], [7, 7, 2, 7, 4, 5, 6, 7, 7, 9, 7, 11], [11, 11, 2, 11, 4, 5, 6, 11, 11, 9, 11, 11], [5, 5, 2, 5, 4, 5, 6, 5, 5, 9, 5, 5], [0, 0, 2, 0, 4, 0, 6, 0, 0, 9, 0, 0]]⟩,
  ⟨[1, 4, 6, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 4, 11], [0, 1, 2, 3, 1, 5, 6, 7, 8, 9, 1, 11], [0, 6, 2, 3, 6, 5, 6, 7, 8, 9, 6, 11], [0, 11, 2, 3, 11, 5, 11, 7, 8, 9, 11, 11], [0, 5, 2, 3, 5, 5, 5, 7, 8, 9, 5, 5], [0, 0, 2, 3, 0, 0, 0, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 5, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 4, 11, 6, 7, 8, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 5], [0, 0, 2, 3, 4, 0, 6, 7, 8, 9, 10, 0]]⟩]
def tips : Fin 4 → Fin 12 := ![2, 5, 6, 7]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[2, 1, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[2, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[2, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[5, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128]]
def entry (i j : Fin 4) : CycleWitness 12 := table[4*i.val+j.val]?.getD ⟨[],0,[]⟩
theorem cocycle_checks : weights.all (fun w => decide (@CocycleRows 12 coreRows w)) = true := by decide +kernel
theorem weights_listed : ∀ i j : Fin 4, i < j → weights.contains (entry i j).weights = true := by decide +kernel
theorem paths_checked : ∀ i j : Fin 4, i < j → (entry i j).PathValid coreOrder (tips i) (tips j) := by decide +kernel
theorem entry_valid : ∀ i j : Fin 4, i < j → (entry i j).Valid coreOrder (tips i) (tips j) := by
  intro i j lt
  exact ⟨of_decide_eq_true (List.all_eq_true.mp cocycle_checks _
    (List.contains_iff_mem.mp (weights_listed i j lt))),paths_checked i j lt⟩

theorem ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder coreOrder)) 4 := by
  refine ⟨checkCategoricalPieces_sound coreOrder (pieces := cover) (by decide +kernel), ?_⟩
  intro c small charts
  have bound := ordinary_lower_of_cycle_bank coreOrder tips entry entry_valid charts
  omega

def faces : Faces := [1, 2, 4, 6, 8, 10, 16, 18, 32, 33, 34, 64, 66, 128, 130, 256, 257, 258, 512, 513, 514, 1024, 1028, 1032, 1040, 2048, 2052, 2080, 2112, 2176]
def subdivision : Rows := [590336, 1201320, 71303176, 0, 8388640, 0, 16777344, 0, 134219264, 0, 0, 268439552, 0, 536887296, 0, 196608, 0, 0, 1572864, 0, 0, 29360128, 0, 0, 0, 1006632960, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[10, 1032, 33, 66, 2052, 6, 2080, 130, 257], [⟨11,12,true⟩, ⟨12,1,false⟩, ⟨13,14,true⟩, ⟨14,1,false⟩, ⟨15,16,true⟩, ⟨16,0,false⟩, ⟨0,9,true⟩, ⟨9,8,false⟩, ⟨8,27,true⟩, ⟨21,23,true⟩, ⟨23,4,false⟩, ⟨4,5,true⟩, ⟨5,1,false⟩, ⟨1,3,true⟩, ⟨3,2,false⟩, ⟨2,26,true⟩, ⟨26,25,false⟩, ⟨25,27,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1028, 34, 514, 18, 2176, 2112, 258, 1040, 513, 10, 66], [⟨0,19,true⟩, ⟨2,22,true⟩, ⟨4,5,true⟩, ⟨5,1,false⟩, ⟨8,10,true⟩, ⟨10,1,false⟩, ⟨13,29,true⟩, ⟨15,17,true⟩, ⟨17,1,false⟩, ⟨19,18,false⟩, ⟨18,20,true⟩, ⟨20,1,false⟩, ⟨22,21,false⟩, ⟨21,24,true⟩, ⟨24,6,false⟩, ⟨6,7,true⟩, ⟨7,1,false⟩, ⟨1,12,true⟩, ⟨12,11,false⟩, ⟨11,28,true⟩, ⟨28,25,false⟩, ⟨25,29,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 4 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q005

namespace Q006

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

end Q006

end ThirteenShallowEightLowerTargets.FourCores
