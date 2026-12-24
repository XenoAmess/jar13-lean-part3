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

namespace Q040

def coreRows : Rows := [1792, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1276]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 11, 11, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 5, 6, 7, 8, 9, 11, 11], [10, 10, 10, 3, 4, 5, 6, 7, 8, 9, 10, 10], [0, 0, 0, 3, 4, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 3, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 8, 1, 10, 11], [3, 3, 2, 3, 4, 5, 6, 7, 8, 3, 10, 11], [11, 11, 2, 11, 4, 5, 6, 7, 8, 11, 10, 11], [10, 10, 2, 10, 4, 5, 6, 7, 8, 10, 10, 10], [0, 0, 2, 0, 4, 5, 6, 7, 8, 0, 0, 0]]⟩,
  ⟨[0, 1, 4, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 1, 9, 10, 11], [4, 4, 2, 3, 4, 5, 6, 7, 4, 9, 10, 11], [11, 11, 2, 3, 11, 5, 6, 7, 11, 9, 10, 11], [10, 10, 2, 3, 10, 5, 6, 7, 10, 9, 10, 10], [0, 0, 2, 3, 0, 5, 6, 7, 0, 9, 0, 0]]⟩,
  ⟨[1, 5, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 11, 2, 3, 4, 11, 6, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 10, 6, 7, 8, 9, 10, 10], [0, 0, 2, 3, 4, 0, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[1, 6, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 11, 2, 3, 4, 5, 11, 7, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 10, 7, 8, 9, 10, 10], [0, 0, 2, 3, 4, 5, 0, 7, 8, 9, 0, 0]]⟩,
  ⟨[1, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 11, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [0, 10, 2, 3, 4, 5, 6, 10, 8, 9, 10, 10], [0, 0, 2, 3, 4, 5, 6, 0, 8, 9, 0, 0]]⟩]
def tips : Fin 6 → Fin 12 := ![2, 3, 4, 5, 6, 7]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8],11,[2, 1, 3]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16],11,[2, 1, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[2, 1, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[2, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[2, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16],11,[3, 1, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[3, 1, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[3, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[3, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[4, 1, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[4, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[4, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[5, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128]]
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

def faces : Faces := [1, 2, 4, 6, 8, 10, 16, 18, 32, 34, 64, 66, 128, 130, 256, 257, 258, 512, 513, 514, 1024, 1025, 2048, 2052, 2056, 2064, 2080, 2112, 2176, 3072]
def subdivision : Rows := [2392064, 600744, 8388616, 0, 16777248, 0, 33554560, 0, 67109376, 0, 134219776, 0, 268443648, 0, 98304, 0, 0, 786432, 0, 0, 538968064, 0, 1065353216, 0, 0, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[6, 2112, 257, 2176, 130, 2080, 3072, 1025, 10], [⟨2,3,true⟩, ⟨3,1,false⟩, ⟨4,5,true⟩, ⟨5,1,false⟩, ⟨1,13,true⟩, ⟨8,26,true⟩, ⟨10,27,true⟩, ⟨13,12,false⟩, ⟨12,28,true⟩, ⟨14,15,true⟩, ⟨15,0,false⟩, ⟨0,21,true⟩, ⟨21,20,false⟩, ⟨20,29,true⟩, ⟨26,22,false⟩, ⟨27,22,false⟩, ⟨28,22,false⟩, ⟨22,29,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[2056, 2052, 18, 513, 2064, 34, 514, 258, 66], [⟨0,18,true⟩, ⟨2,23,true⟩, ⟨4,24,true⟩, ⟨8,9,true⟩, ⟨9,1,false⟩, ⟨10,11,true⟩, ⟨11,1,false⟩, ⟨14,16,true⟩, ⟨16,1,false⟩, ⟨18,17,false⟩, ⟨17,19,true⟩, ⟨19,1,false⟩, ⟨1,7,true⟩, ⟨7,6,false⟩, ⟨6,25,true⟩, ⟨23,22,false⟩, ⟨24,22,false⟩, ⟨22,25,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q040

namespace Q041

def coreRows : Rows := [1804, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1276]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 10, 10, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 5, 6, 7, 8, 9, 11, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 2, 2], [0, 0, 0, 3, 4, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 3, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 10, 2, 10, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 11, 4, 5, 6, 7, 8, 9, 11, 11], [2, 2, 2, 2, 4, 5, 6, 7, 8, 9, 2, 2], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 4, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 8, 1, 10, 11], [4, 4, 2, 3, 4, 5, 6, 7, 8, 4, 10, 11], [11, 11, 2, 3, 11, 5, 6, 7, 8, 11, 10, 11], [2, 2, 2, 3, 2, 5, 6, 7, 8, 2, 10, 2], [0, 0, 0, 3, 0, 5, 6, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 1, 5, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 1, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 5, 9, 10, 11], [11, 11, 2, 3, 4, 11, 6, 7, 11, 9, 10, 11], [2, 2, 2, 3, 4, 2, 6, 7, 2, 9, 10, 2], [0, 0, 0, 3, 4, 0, 6, 7, 0, 9, 10, 0]]⟩,
  ⟨[1, 6, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 11, 2, 3, 4, 5, 11, 7, 8, 9, 10, 11], [0, 2, 2, 3, 4, 5, 2, 7, 8, 9, 10, 2], [0, 0, 0, 3, 4, 5, 0, 7, 8, 9, 10, 0]]⟩,
  ⟨[1, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 11, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [0, 2, 2, 3, 4, 5, 6, 2, 8, 9, 10, 2], [0, 0, 0, 3, 4, 5, 6, 0, 8, 9, 10, 0]]⟩]
def tips : Fin 6 → Fin 12 := ![2, 3, 4, 5, 6, 7]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[2, 0, 3]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16],11,[2, 1, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[2, 1, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[2, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[2, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16],11,[3, 1, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[3, 1, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[3, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[3, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[4, 1, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[4, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[4, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[5, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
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

def faces : Faces := [1, 2, 4, 5, 6, 8, 9, 10, 16, 18, 32, 34, 64, 66, 128, 130, 256, 257, 258, 512, 513, 514, 1024, 1025, 1028, 1029, 1032, 1033, 2048, 2052, 2056, 2064, 2080, 2112, 2176, 3072, 3076, 3080]
def subdivision : Rows := [177340488, 2402960, 69306679320, 33554432, 0, 138714022080, 134217728, 0, 2147484160, 0, 4294969344, 0, 8589942784, 0, 17179901952, 0, 393216, 0, 0, 3145728, 0, 0, 240778215424, 167772160, 68753031168, 0, 137573171200, 0, 274341036032, 68719476736, 137438953472, 0, 0, 0, 0, 206158430208, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[1029, 3080, 18, 130, 2080, 6, 258, 2112, 514], [⟨3,25,true⟩, ⟨0,23,true⟩, ⟨8,9,true⟩, ⟨9,1,false⟩, ⟨10,32,true⟩, ⟨12,33,true⟩, ⟨14,15,true⟩, ⟨15,1,false⟩, ⟨16,18,true⟩, ⟨18,1,false⟩, ⟨19,21,true⟩, ⟨21,1,false⟩, ⟨1,4,true⟩, ⟨4,2,false⟩, ⟨2,24,true⟩, ⟨23,25,true⟩, ⟨24,25,true⟩, ⟨25,22,false⟩, ⟨26,37,true⟩, ⟨5,30,true⟩, ⟨22,35,true⟩, ⟨30,37,true⟩, ⟨32,28,false⟩, ⟨33,28,false⟩, ⟨28,35,true⟩, ⟨35,37,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1033, 3076, 2176, 10, 66, 2064, 513, 34, 257], [⟨6,27,true⟩, ⟨8,31,true⟩, ⟨10,11,true⟩, ⟨11,1,false⟩, ⟨12,13,true⟩, ⟨13,1,false⟩, ⟨1,7,true⟩, ⟨7,5,false⟩, ⟨5,26,true⟩, ⟨14,34,true⟩, ⟨16,17,true⟩, ⟨17,0,false⟩, ⟨19,20,true⟩, ⟨20,0,false⟩, ⟨0,23,true⟩, ⟨23,27,true⟩, ⟨24,36,true⟩, ⟨2,29,true⟩, ⟨26,27,true⟩, ⟨27,22,false⟩, ⟨22,35,true⟩, ⟨29,36,true⟩, ⟨31,28,false⟩, ⟨34,28,false⟩, ⟨28,35,true⟩, ⟨35,36,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q041

namespace Q042

def coreRows : Rows := [1820, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 1276]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 10, 10, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 5, 6, 7, 8, 9, 11, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 2, 2], [0, 0, 0, 3, 4, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 3, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 10, 2, 10, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 11, 4, 5, 6, 7, 8, 9, 11, 11], [2, 2, 2, 2, 4, 5, 6, 7, 8, 9, 2, 2], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 4, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 10, 2, 3, 10, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 11, 5, 6, 7, 8, 9, 11, 11], [2, 2, 2, 3, 2, 5, 6, 7, 8, 9, 2, 2], [0, 0, 0, 3, 0, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 5, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 8, 1, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 5, 10, 11], [11, 11, 2, 3, 4, 11, 6, 7, 8, 11, 10, 11], [2, 2, 2, 3, 4, 2, 6, 7, 8, 2, 10, 2], [0, 0, 0, 3, 4, 0, 6, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 1, 6, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 1, 9, 10, 11], [6, 6, 2, 3, 4, 5, 6, 7, 6, 9, 10, 11], [11, 11, 2, 3, 4, 5, 11, 7, 11, 9, 10, 11], [2, 2, 2, 3, 4, 5, 2, 7, 2, 9, 10, 2], [0, 0, 0, 3, 4, 5, 0, 7, 0, 9, 10, 0]]⟩,
  ⟨[1, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 11, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [0, 2, 2, 3, 4, 5, 6, 2, 8, 9, 10, 2], [0, 0, 0, 3, 4, 5, 6, 0, 8, 9, 10, 0]]⟩]
def tips : Fin 6 → Fin 12 := ![2, 3, 4, 5, 6, 7]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[2, 0, 3]⟩, ⟨[0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[2, 0, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[2, 1, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[2, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[2, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[3, 0, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[3, 1, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[3, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[3, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[4, 1, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[4, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[4, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[5, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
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

def faces : Faces := [1, 2, 4, 5, 6, 8, 9, 10, 16, 17, 18, 32, 34, 64, 66, 128, 130, 256, 257, 258, 512, 513, 514, 1024, 1025, 1028, 1029, 1032, 1033, 1040, 1041, 2048, 2052, 2056, 2064, 2080, 2112, 2176, 3072, 3076, 3080, 3088]
def subdivision : Rows := [1428423240, 4805776, 554151444504, 67108864, 0, 1108504215744, 268435456, 0, 2217813739008, 1073741824, 0, 34359742464, 0, 68719493120, 0, 137439019008, 0, 786432, 0, 0, 6291456, 0, 0, 4125299310592, 1409286144, 549822922752, 0, 1099780063232, 0, 2200096997376, 0, 4393751543808, 549755813888, 1099511627776, 2199023255552, 0, 0, 0, 3848290697216, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[2176, 2080, 10, 513, 130, 66, 18, 6, 5], [⟨5,7,true⟩, ⟨7,1,false⟩, ⟨8,10,true⟩, ⟨10,1,false⟩, ⟨11,35,true⟩, ⟨13,14,true⟩, ⟨14,1,false⟩, ⟨20,21,true⟩, ⟨21,0,false⟩, ⟨0,3,true⟩, ⟨3,2,false⟩, ⟨2,4,true⟩, ⟨4,1,false⟩, ⟨1,16,true⟩, ⟨16,15,false⟩, ⟨15,37,true⟩, ⟨35,31,false⟩, ⟨31,37,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1033, 258, 3080, 1029, 3076, 2112, 257, 34, 514, 3088, 1041], [⟨3,26,true⟩, ⟨6,28,true⟩, ⟨9,30,true⟩, ⟨11,12,true⟩, ⟨12,1,false⟩, ⟨13,36,true⟩, ⟨20,22,true⟩, ⟨22,1,false⟩, ⟨1,19,true⟩, ⟨19,17,false⟩, ⟨17,18,true⟩, ⟨18,0,false⟩, ⟨0,24,true⟩, ⟨24,23,false⟩, ⟨26,25,false⟩, ⟨25,39,true⟩, ⟨2,32,true⟩, ⟨28,27,false⟩, ⟨27,40,true⟩, ⟨5,33,true⟩, ⟨30,29,false⟩, ⟨29,41,true⟩, ⟨8,34,true⟩, ⟨23,38,true⟩, ⟨32,39,true⟩, ⟨33,40,true⟩, ⟨34,41,true⟩, ⟨36,31,false⟩, ⟨31,38,true⟩, ⟨39,38,false⟩, ⟨40,38,false⟩, ⟨38,41,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q042

namespace Q043

def coreRows : Rows := [1852, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 60, 1276]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 10, 10, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 5, 6, 7, 8, 9, 11, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 2, 2], [0, 0, 0, 3, 4, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 3, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 10, 2, 10, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 11, 4, 5, 6, 7, 8, 9, 11, 11], [2, 2, 2, 2, 4, 5, 6, 7, 8, 9, 2, 2], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 4, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 10, 2, 3, 10, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 11, 5, 6, 7, 8, 9, 11, 11], [2, 2, 2, 3, 2, 5, 6, 7, 8, 9, 2, 2], [0, 0, 0, 3, 0, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 5, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 10, 2, 3, 4, 10, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 4, 11, 6, 7, 8, 9, 11, 11], [2, 2, 2, 3, 4, 2, 6, 7, 8, 9, 2, 2], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 6, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 8, 1, 10, 11], [6, 6, 2, 3, 4, 5, 6, 7, 8, 6, 10, 11], [11, 11, 2, 3, 4, 5, 11, 7, 8, 11, 10, 11], [2, 2, 2, 3, 4, 5, 2, 7, 8, 2, 10, 2], [0, 0, 0, 3, 4, 5, 0, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 1, 7, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 1, 9, 10, 11], [7, 7, 2, 3, 4, 5, 6, 7, 7, 9, 10, 11], [11, 11, 2, 3, 4, 5, 6, 11, 11, 9, 10, 11], [2, 2, 2, 3, 4, 5, 6, 2, 2, 9, 10, 2], [0, 0, 0, 3, 4, 5, 6, 0, 0, 9, 10, 0]]⟩]
def tips : Fin 6 → Fin 12 := ![2, 3, 4, 5, 6, 7]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[2, 0, 3]⟩, ⟨[0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[2, 0, 4]⟩, ⟨[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[2, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[2, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[2, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[3, 0, 4]⟩, ⟨[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[3, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[3, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[3, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[4, 0, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[4, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[4, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[5, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 1, 7]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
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

def faces : Faces := [1, 2, 4, 5, 6, 8, 9, 10, 16, 17, 18, 32, 33, 34, 64, 66, 128, 130, 256, 257, 258, 512, 513, 514, 1024, 1025, 1028, 1029, 1032, 1033, 1040, 1041, 1056, 1057, 2048, 2052, 2056, 2064, 2080, 2112, 2176, 3072, 3076, 3080, 3088, 3104]
def subdivision : Rows := [11446784584, 9610384, 4432607576088, 134217728, 0, 8865617805504, 536870912, 0, 17732846224896, 2147483648, 0, 35472134909952, 8589934592, 0, 549755846656, 0, 1099511758848, 0, 1572864, 0, 0, 12582912, 0, 0, 68186867236864, 11408506880, 4398180728832, 0, 8796629893120, 0, 17594333528064, 0, 35192962023424, 0, 70334384439296, 4398046511104, 8796093022208, 17592186044416, 35184372088832, 0, 0, 65970697666560, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[1033, 3104, 1029, 1057, 130, 66, 18, 514, 6, 258], [⟨3,27,true⟩, ⟨6,29,true⟩, ⟨5,28,true⟩, ⟨8,10,true⟩, ⟨10,1,false⟩, ⟨12,33,true⟩, ⟨0,25,true⟩, ⟨14,15,true⟩, ⟨15,1,false⟩, ⟨16,17,true⟩, ⟨17,1,false⟩, ⟨18,20,true⟩, ⟨20,1,false⟩, ⟨21,23,true⟩, ⟨23,1,false⟩, ⟨1,4,true⟩, ⟨4,2,false⟩, ⟨2,26,true⟩, ⟨25,24,false⟩, ⟨26,27,true⟩, ⟨27,24,false⟩, ⟨28,29,true⟩, ⟨29,24,false⟩, ⟨33,32,false⟩, ⟨32,45,true⟩, ⟨11,38,true⟩, ⟨24,41,true⟩, ⟨38,45,true⟩, ⟨34,41,true⟩, ⟨41,45,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[3076, 3080, 3088, 1041, 34, 10, 513, 2112, 257, 2176], [⟨9,31,true⟩, ⟨11,13,true⟩, ⟨13,1,false⟩, ⟨1,7,true⟩, ⟨7,5,false⟩, ⟨14,39,true⟩, ⟨16,40,true⟩, ⟨18,19,true⟩, ⟨19,0,false⟩, ⟨21,22,true⟩, ⟨22,0,false⟩, ⟨0,25,true⟩, ⟨25,31,true⟩, ⟨26,42,true⟩, ⟨2,35,true⟩, ⟨28,43,true⟩, ⟨5,36,true⟩, ⟨31,30,false⟩, ⟨30,44,true⟩, ⟨8,37,true⟩, ⟨24,41,true⟩, ⟨35,42,true⟩, ⟨36,43,true⟩, ⟨37,44,true⟩, ⟨39,34,false⟩, ⟨40,34,false⟩, ⟨34,41,true⟩, ⟨42,41,false⟩, ⟨43,41,false⟩, ⟨41,44,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q043

end ThirteenShallowEightLowerTargets.LowerCores
