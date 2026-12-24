module

public import ThirteenShallowEightLowerTargetProofSupport
public import FiniteTopologyLSCategoricalPieces
public import FiniteTopologyLSFirstSubdivisionBeatCover
public import ThirteenShallowEightLowerTargetSparseFive

@[expose] public section

namespace ThirteenShallowEightLowerTargets.LowerCores

open FiniteTopology Topology
open ThirteenShallowEightSeven (CycleWitness CocycleRows ordinary_lower_of_cycle_bank)

set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Q008

def coreRows : Rows := [1932, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1148]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 10, 10, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 5, 6, 7, 8, 9, 11, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 2, 2], [0, 0, 0, 3, 4, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 3, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 10, 2, 10, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 11, 4, 5, 6, 7, 8, 9, 11, 11], [2, 2, 2, 2, 4, 5, 6, 7, 8, 9, 2, 2], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 4, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 8, 1, 10, 11], [4, 4, 2, 3, 4, 5, 6, 7, 8, 4, 10, 11], [11, 11, 2, 3, 11, 5, 6, 7, 8, 11, 10, 11], [2, 2, 2, 3, 2, 5, 6, 7, 8, 2, 10, 2], [0, 0, 0, 3, 0, 5, 6, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 1, 5, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 1, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 5, 9, 10, 11], [11, 11, 2, 3, 4, 11, 6, 7, 11, 9, 10, 11], [2, 2, 2, 3, 4, 2, 6, 7, 2, 9, 10, 2], [0, 0, 0, 3, 4, 0, 6, 7, 0, 9, 10, 0]]⟩,
  ⟨[0, 1, 6, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 1, 8, 9, 10, 11], [6, 6, 2, 3, 4, 5, 6, 6, 8, 9, 10, 11], [11, 11, 2, 3, 4, 5, 11, 11, 8, 9, 10, 11], [2, 2, 2, 3, 4, 5, 2, 2, 8, 9, 10, 2], [0, 0, 0, 3, 4, 5, 0, 0, 8, 9, 10, 0]]⟩]
def tips : Fin 5 → Fin 12 := ![2, 3, 4, 5, 6]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[2, 0, 3]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16],11,[2, 1, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[2, 1, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[2, 1, 6]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16],11,[3, 1, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[3, 1, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[3, 1, 6]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[4, 1, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[4, 1, 6]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[5, 1, 6]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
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

def faces : Faces := [1, 2, 4, 5, 6, 8, 9, 10, 16, 18, 32, 34, 64, 66, 128, 129, 130, 256, 257, 258, 512, 513, 514, 1024, 1025, 1028, 1029, 1032, 1033, 2048, 2052, 2056, 2064, 2080, 2112, 3072, 3076, 3080]
def subdivision : Rows := [354713672, 4795024, 69893881880, 67108864, 0, 139989090496, 268435456, 0, 4294967808, 0, 8589936640, 0, 17179877376, 0, 98304, 0, 0, 786432, 0, 0, 6291456, 0, 0, 241038262272, 335544320, 68786585600, 0, 137707388928, 0, 273804165120, 68719476736, 137438953472, 0, 0, 0, 206158430208, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[1033, 3080, 2112, 18, 66, 6, 257, 2080, 130], [⟨2,4,true⟩, ⟨4,1,false⟩, ⟨6,28,true⟩, ⟨8,9,true⟩, ⟨9,1,false⟩, ⟨10,33,true⟩, ⟨14,16,true⟩, ⟨16,1,false⟩, ⟨1,13,true⟩, ⟨13,12,false⟩, ⟨12,34,true⟩, ⟨17,18,true⟩, ⟨18,0,false⟩, ⟨0,24,true⟩, ⟨24,28,true⟩, ⟨28,27,false⟩, ⟨27,37,true⟩, ⟨5,31,true⟩, ⟨23,35,true⟩, ⟨31,37,true⟩, ⟨33,29,false⟩, ⟨34,29,false⟩, ⟨29,35,true⟩, ⟨35,37,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1029, 3076, 514, 10, 129, 2064, 258, 34, 513], [⟨3,26,true⟩, ⟨5,7,true⟩, ⟨7,1,false⟩, ⟨8,32,true⟩, ⟨10,11,true⟩, ⟨11,1,false⟩, ⟨14,15,true⟩, ⟨15,0,false⟩, ⟨17,19,true⟩, ⟨19,1,false⟩, ⟨1,22,true⟩, ⟨22,20,false⟩, ⟨20,21,true⟩, ⟨21,0,false⟩, ⟨0,24,true⟩, ⟨24,26,true⟩, ⟨26,25,false⟩, ⟨25,36,true⟩, ⟨2,30,true⟩, ⟨23,35,true⟩, ⟨30,36,true⟩, ⟨32,29,false⟩, ⟨29,35,true⟩, ⟨35,36,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q008

namespace Q009

def coreRows : Rows := [1984, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1084]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 11, 11, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 5, 6, 7, 8, 9, 11, 11], [10, 10, 10, 3, 4, 5, 6, 7, 8, 9, 10, 10], [0, 0, 0, 3, 4, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 3, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 8, 1, 10, 11], [3, 3, 2, 3, 4, 5, 6, 7, 8, 3, 10, 11], [11, 11, 2, 11, 4, 5, 6, 7, 8, 11, 10, 11], [10, 10, 2, 10, 4, 5, 6, 7, 8, 10, 10, 10], [0, 0, 2, 0, 4, 5, 6, 7, 8, 0, 0, 0]]⟩,
  ⟨[0, 1, 4, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 1, 9, 10, 11], [4, 4, 2, 3, 4, 5, 6, 7, 4, 9, 10, 11], [11, 11, 2, 3, 11, 5, 6, 7, 11, 9, 10, 11], [10, 10, 2, 3, 10, 5, 6, 7, 10, 9, 10, 10], [0, 0, 2, 3, 0, 5, 6, 7, 0, 9, 0, 0]]⟩,
  ⟨[0, 1, 5, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 1, 8, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 5, 8, 9, 10, 11], [11, 11, 2, 3, 4, 11, 6, 11, 8, 9, 10, 11], [10, 10, 2, 3, 4, 10, 6, 10, 8, 9, 10, 10], [0, 0, 2, 3, 4, 0, 6, 0, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 6],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]]⟩]

theorem ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder coreOrder)) 5 := by
  refine ⟨checkCategoricalPieces_sound coreOrder (pieces := cover) (by decide +kernel), ?_⟩
  intro c small charts
  have bound := SparseFive.lower coreOrder charts
  omega

def faces : Faces := [1, 2, 4, 6, 8, 10, 16, 18, 32, 34, 64, 65, 66, 128, 129, 130, 256, 257, 258, 512, 513, 514, 1024, 1025, 2048, 2052, 2056, 2064, 2080, 3072]
def subdivision : Rows := [9586688, 2396840, 33554440, 0, 67108896, 0, 134217856, 0, 268435968, 0, 6144, 0, 0, 49152, 0, 0, 393216, 0, 0, 3145728, 0, 0, 545259520, 0, 1040187392, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[6, 2064, 129, 2080, 66, 2056, 3072, 513, 10, 65], [⟨2,3,true⟩, ⟨3,1,false⟩, ⟨6,27,true⟩, ⟨8,28,true⟩, ⟨13,14,true⟩, ⟨14,0,false⟩, ⟨19,20,true⟩, ⟨20,0,false⟩, ⟨0,11,true⟩, ⟨11,10,false⟩, ⟨10,12,true⟩, ⟨12,1,false⟩, ⟨1,5,true⟩, ⟨5,4,false⟩, ⟨4,26,true⟩, ⟨22,29,true⟩, ⟨26,24,false⟩, ⟨27,24,false⟩, ⟨28,24,false⟩, ⟨24,29,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1025, 514, 18, 257, 2052, 34, 258, 130, 65, 6], [⟨6,7,true⟩, ⟨7,1,false⟩, ⟨8,9,true⟩, ⟨9,1,false⟩, ⟨10,11,true⟩, ⟨11,0,false⟩, ⟨13,15,true⟩, ⟨15,1,false⟩, ⟨19,21,true⟩, ⟨21,1,false⟩, ⟨22,23,true⟩, ⟨23,0,false⟩, ⟨0,17,true⟩, ⟨17,16,false⟩, ⟨16,18,true⟩, ⟨18,1,false⟩, ⟨1,3,true⟩, ⟨3,2,false⟩, ⟨2,25,true⟩, ⟨24,25,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q009

namespace Q010

def coreRows : Rows := [2040, 120, 56, 0, 0, 0, 0, 0, 0, 0, 0, 1984]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 10, 11], [10, 10, 10, 10, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 11, 11], [6, 6, 6, 6, 4, 5, 6, 7, 8, 9, 6, 6], [0, 0, 0, 0, 4, 5, 0, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 2, 4, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 0, 5, 6, 7, 8, 9, 10, 11], [9, 9, 9, 3, 9, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 11, 5, 6, 7, 8, 11, 10, 11], [6, 6, 6, 3, 6, 5, 6, 7, 8, 6, 10, 6], [0, 0, 0, 3, 0, 5, 0, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 1, 2, 5, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 10, 11], [8, 8, 8, 3, 4, 8, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 11, 6, 7, 11, 9, 10, 11], [6, 6, 6, 3, 4, 6, 6, 7, 6, 9, 10, 6], [0, 0, 0, 3, 4, 0, 0, 7, 0, 9, 10, 0]]⟩,
  ⟨[0, 1, 6, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 4, 5, 11, 7, 8, 9, 10, 11], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 6], [0, 0, 2, 3, 4, 5, 0, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [6, 1, 2, 3, 4, 5, 6, 6, 8, 9, 10, 6], [0, 1, 2, 3, 4, 5, 0, 0, 8, 9, 10, 0]]⟩]
def tips : Fin 5 → Fin 12 := ![6, 7, 8, 9, 10]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[6, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[6, 0, 9]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[6, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[7, 0, 9]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[7, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[8, 0, 9]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[8, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[9, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024]]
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

def faces : Faces := [1, 2, 4, 8, 9, 10, 12, 16, 17, 18, 20, 32, 33, 34, 36, 64, 65, 66, 128, 129, 256, 257, 512, 513, 1024, 1025, 2048, 2112, 2176, 2304, 2560, 3072]
def subdivision : Rows := [44634384, 139808, 17472, 112, 0, 0, 0, 1792, 0, 0, 0, 28672, 0, 0, 0, 134414336, 0, 0, 268959744, 0, 538968064, 0, 1082130432, 0, 2181038080, 0, 4160749568, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[34, 3072, 1025, 36, 2304, 10, 9, 513, 17, 2176], [⟨2,14,true⟩, ⟨7,8,true⟩, ⟨8,0,false⟩, ⟨14,11,false⟩, ⟨11,13,true⟩, ⟨13,1,false⟩, ⟨1,5,true⟩, ⟨5,3,false⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨18,28,true⟩, ⟨20,29,true⟩, ⟨22,23,true⟩, ⟨23,0,false⟩, ⟨0,25,true⟩, ⟨25,24,false⟩, ⟨24,31,true⟩, ⟨28,26,false⟩, ⟨29,26,false⟩, ⟨26,31,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[2112, 66, 2560, 257, 65, 129, 20, 18, 12, 33], [⟨3,6,true⟩, ⟨6,2,false⟩, ⟨2,10,true⟩, ⟨10,7,false⟩, ⟨7,9,true⟩, ⟨9,1,false⟩, ⟨1,17,true⟩, ⟨11,12,true⟩, ⟨12,0,false⟩, ⟨17,15,false⟩, ⟨18,19,true⟩, ⟨19,0,false⟩, ⟨20,21,true⟩, ⟨21,0,false⟩, ⟨0,16,true⟩, ⟨16,15,false⟩, ⟨15,27,true⟩, ⟨22,30,true⟩, ⟨27,26,false⟩, ⟨26,30,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q010

namespace Q011

def coreRows : Rows := [2040, 120, 120, 0, 0, 0, 0, 0, 0, 0, 0, 1928]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 11, 4, 5, 6, 7, 8, 9, 10, 11], [3, 3, 3, 3, 4, 5, 6, 7, 8, 9, 10, 3], [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[0, 1, 2, 4, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 4, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 0, 5, 6, 7, 8, 9, 10, 11], [10, 10, 10, 3, 10, 5, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 11, 5, 6, 7, 8, 9, 11, 11], [3, 3, 3, 3, 3, 5, 6, 7, 8, 9, 3, 3], [0, 0, 0, 0, 0, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 2, 5, 9, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 10, 11], [9, 9, 9, 3, 4, 9, 6, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 11, 6, 7, 8, 11, 10, 11], [3, 3, 3, 3, 4, 3, 6, 7, 8, 3, 10, 3], [0, 0, 0, 0, 4, 0, 6, 7, 8, 0, 10, 0]]⟩,
  ⟨[0, 1, 2, 6, 8, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 6, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 3, 4, 5, 0, 7, 8, 9, 10, 11], [8, 8, 8, 3, 4, 5, 8, 7, 8, 9, 10, 11], [11, 11, 11, 3, 4, 5, 11, 7, 11, 9, 10, 11], [3, 3, 3, 3, 4, 5, 3, 7, 3, 9, 10, 3], [0, 0, 0, 0, 4, 5, 0, 7, 0, 9, 10, 0]]⟩,
  ⟨[0, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 1, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [3, 1, 2, 3, 4, 5, 6, 3, 8, 9, 10, 3], [0, 1, 2, 0, 4, 5, 6, 0, 8, 9, 10, 0]]⟩]
def tips : Fin 5 → Fin 12 := ![3, 7, 8, 9, 10]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[3, 0, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[3, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[3, 0, 9]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[3, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 0, 8]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[7, 0, 9]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[7, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512],11,[8, 0, 9]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[8, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024],11,[9, 0, 10]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024]]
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

def faces : Faces := [1, 2, 4, 8, 9, 10, 12, 16, 17, 18, 20, 32, 33, 34, 36, 64, 65, 66, 68, 128, 129, 256, 257, 512, 513, 1024, 1025, 2048, 2056, 2176, 2304, 2560, 3072]
def subdivision : Rows := [89198864, 139808, 279616, 268435568, 0, 0, 0, 1792, 0, 0, 0, 28672, 0, 0, 0, 458752, 0, 0, 0, 537919488, 0, 1077936128, 0, 2164260864, 0, 4362076160, 0, 8321499136, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[68, 17, 18, 3072, 12, 66, 513, 33, 2056, 2176], [⟨11,12,true⟩, ⟨12,0,false⟩, ⟨19,29,true⟩, ⟨23,24,true⟩, ⟨24,0,false⟩, ⟨0,8,true⟩, ⟨8,7,false⟩, ⟨7,9,true⟩, ⟨9,1,false⟩, ⟨1,17,true⟩, ⟨17,15,false⟩, ⟨15,18,true⟩, ⟨18,2,false⟩, ⟨2,6,true⟩, ⟨6,3,false⟩, ⟨3,28,true⟩, ⟨25,32,true⟩, ⟨28,27,false⟩, ⟨29,27,false⟩, ⟨27,32,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[2304, 20, 2560, 257, 10, 36, 65, 9, 1025, 129, 34], [⟨7,10,true⟩, ⟨10,2,false⟩, ⟨2,14,true⟩, ⟨14,11,false⟩, ⟨11,13,true⟩, ⟨13,1,false⟩, ⟨1,5,true⟩, ⟨5,3,false⟩, ⟨3,4,true⟩, ⟨4,0,false⟩, ⟨15,16,true⟩, ⟨16,0,false⟩, ⟨19,20,true⟩, ⟨20,0,false⟩, ⟨23,31,true⟩, ⟨25,26,true⟩, ⟨26,0,false⟩, ⟨0,22,true⟩, ⟨22,21,false⟩, ⟨21,30,true⟩, ⟨30,27,false⟩, ⟨27,31,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 5 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q011

end ThirteenShallowEightLowerTargets.LowerCores
