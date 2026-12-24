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

namespace Q036

def coreRows : Rows := [504, 1984, 2040, 0, 0, 0, 0, 0, 0, 0, 0]
theorem coreOrder : StrictOrder 11 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 10, 2, 2, 4, 5, 6, 7, 8, 9, 10], [10, 10, 10, 10, 4, 5, 6, 7, 8, 9, 10], [1, 1, 1, 1, 4, 5, 6, 7, 8, 9, 1], [6, 6, 6, 6, 4, 5, 6, 7, 8, 9, 6], [0, 0, 0, 0, 4, 5, 0, 7, 8, 9, 0]]⟩,
  ⟨[0, 1, 2, 4, 9],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 9, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 9, 2, 3, 2, 5, 6, 7, 8, 9, 10], [9, 9, 9, 3, 9, 5, 6, 7, 8, 9, 10], [1, 1, 1, 3, 1, 5, 6, 7, 8, 1, 10], [6, 6, 6, 3, 6, 5, 6, 7, 8, 6, 10], [0, 0, 0, 3, 0, 5, 0, 7, 8, 0, 10]]⟩,
  ⟨[0, 2, 5],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 1, 5, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 0, 3, 4, 0, 6, 7, 8, 9, 10]]⟩,
  ⟨[0, 1, 2, 6],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 6, 6, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 3, 4, 5, 0, 7, 8, 9, 10]]⟩,
  ⟨[0, 1, 2, 7],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 7, 7, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 3, 4, 5, 6, 0, 8, 9, 10]]⟩,
  ⟨[0, 1, 2, 8],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [8, 8, 2, 3, 4, 5, 6, 7, 8, 9, 10], [8, 8, 8, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 3, 4, 5, 6, 7, 0, 9, 10]]⟩]
def tips : Fin 6 → Fin 11 := ![3, 4, 5, 6, 7, 8]
def table : List (CycleWitness 11) := [⟨[],0,[]⟩, ⟨[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 4]⟩, ⟨[0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 5]⟩, ⟨[0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 6]⟩, ⟨[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 7]⟩, ⟨[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 5]⟩, ⟨[0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 6]⟩, ⟨[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 7]⟩, ⟨[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 0, 6]⟩, ⟨[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 0, 7]⟩, ⟨[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],2,[5, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[6, 0, 7]⟩, ⟨[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[6, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[7, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0], [0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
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

def faces : Faces := [1, 2, 4, 8, 9, 12, 16, 17, 20, 32, 33, 36, 64, 65, 66, 68, 128, 129, 130, 132, 256, 257, 258, 260, 512, 514, 516, 1024, 1026, 1028]
def subdivision : Rows := [2237584, 306462720, 612927776, 48, 0, 0, 384, 0, 0, 3072, 0, 0, 57344, 0, 0, 0, 917504, 0, 0, 0, 14680064, 0, 0, 0, 100663296, 0, 0, 805306368, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[12, 1026, 132, 36, 130, 65, 516, 68, 257], [⟨3,5,true⟩, ⟨5,2,false⟩, ⟨9,11,true⟩, ⟨11,2,false⟩, ⟨20,21,true⟩, ⟨21,0,false⟩, ⟨0,13,true⟩, ⟨13,12,false⟩, ⟨12,15,true⟩, ⟨15,2,false⟩, ⟨24,26,true⟩, ⟨26,2,false⟩, ⟨2,19,true⟩, ⟨19,16,false⟩, ⟨16,18,true⟩, ⟨18,1,false⟩, ⟨1,28,true⟩, ⟨27,28,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[1028, 33, 20, 17, 514, 9, 260, 66, 258, 129], [⟨3,4,true⟩, ⟨4,0,false⟩, ⟨9,10,true⟩, ⟨10,0,false⟩, ⟨12,14,true⟩, ⟨14,1,false⟩, ⟨16,17,true⟩, ⟨17,0,false⟩, ⟨0,7,true⟩, ⟨7,6,false⟩, ⟨6,8,true⟩, ⟨8,2,false⟩, ⟨24,25,true⟩, ⟨25,1,false⟩, ⟨1,22,true⟩, ⟨22,20,false⟩, ⟨20,23,true⟩, ⟨23,2,false⟩, ⟨2,29,true⟩, ⟨27,29,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q036

namespace Q037

def coreRows : Rows := [504, 2016, 2040, 0, 0, 0, 0, 0, 0, 0, 0]
theorem coreOrder : StrictOrder 11 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 3, 10],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 10, 2, 2, 4, 5, 6, 7, 8, 9, 10], [10, 10, 10, 10, 4, 5, 6, 7, 8, 9, 10], [1, 1, 1, 1, 4, 5, 6, 7, 8, 9, 1], [5, 5, 5, 5, 4, 5, 6, 7, 8, 9, 5], [0, 0, 0, 0, 4, 0, 6, 7, 8, 9, 0]]⟩,
  ⟨[0, 1, 2, 4, 9],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 9, 2, 3, 4, 5, 6, 7, 8, 9, 10], [2, 9, 2, 3, 2, 5, 6, 7, 8, 9, 10], [9, 9, 9, 3, 9, 5, 6, 7, 8, 9, 10], [1, 1, 1, 3, 1, 5, 6, 7, 8, 1, 10], [5, 5, 5, 3, 5, 5, 6, 7, 8, 5, 10], [0, 0, 0, 3, 0, 0, 6, 7, 8, 0, 10]]⟩,
  ⟨[0, 1, 2, 5],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 5, 5, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 10]]⟩,
  ⟨[0, 1, 2, 6],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 6, 6, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 3, 4, 5, 0, 7, 8, 9, 10]]⟩,
  ⟨[0, 1, 2, 7],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 7, 7, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 3, 4, 5, 6, 0, 8, 9, 10]]⟩,
  ⟨[0, 1, 2, 8],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [8, 8, 2, 3, 4, 5, 6, 7, 8, 9, 10], [8, 8, 8, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 3, 4, 5, 6, 7, 0, 9, 10]]⟩]
def tips : Fin 6 → Fin 11 := ![3, 4, 5, 6, 7, 8]
def table : List (CycleWitness 11) := [⟨[],0,[]⟩, ⟨[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 4]⟩, ⟨[0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 5]⟩, ⟨[0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 6]⟩, ⟨[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 7]⟩, ⟨[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],2,[3, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 5]⟩, ⟨[0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 6]⟩, ⟨[0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 7]⟩, ⟨[0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0],2,[4, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[5, 0, 6]⟩, ⟨[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[5, 0, 7]⟩, ⟨[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[5, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[6, 0, 7]⟩, ⟨[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[6, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0],1,[7, 0, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0], [0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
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

def faces : Faces := [1, 2, 4, 8, 9, 12, 16, 17, 20, 32, 33, 34, 36, 64, 65, 66, 68, 128, 129, 130, 132, 256, 257, 258, 260, 512, 514, 516, 1024, 1026, 1028]
def subdivision : Rows := [4474000, 612927488, 1225855264, 48, 0, 0, 384, 0, 0, 7168, 0, 0, 0, 114688, 0, 0, 0, 1835008, 0, 0, 0, 29360128, 0, 0, 0, 201326592, 0, 0, 1610612736, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[17, 36, 258, 1026, 129, 130, 33, 12, 65, 516], [⟨3,5,true⟩, ⟨5,2,false⟩, ⟨6,7,true⟩, ⟨7,0,false⟩, ⟨13,14,true⟩, ⟨14,0,false⟩, ⟨21,23,true⟩, ⟨23,1,false⟩, ⟨25,27,true⟩, ⟨27,2,false⟩, ⟨2,12,true⟩, ⟨12,9,false⟩, ⟨9,10,true⟩, ⟨10,0,false⟩, ⟨0,18,true⟩, ⟨18,17,false⟩, ⟨17,19,true⟩, ⟨19,1,false⟩, ⟨1,29,true⟩, ⟨28,29,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[257, 68, 260, 9, 132, 514, 34, 1028, 20, 66], [⟨3,4,true⟩, ⟨4,0,false⟩, ⟨0,22,true⟩, ⟨6,8,true⟩, ⟨8,2,false⟩, ⟨9,11,true⟩, ⟨11,1,false⟩, ⟨17,20,true⟩, ⟨20,2,false⟩, ⟨22,21,false⟩, ⟨21,24,true⟩, ⟨24,2,false⟩, ⟨25,26,true⟩, ⟨26,1,false⟩, ⟨1,15,true⟩, ⟨15,13,false⟩, ⟨13,16,true⟩, ⟨16,2,false⟩, ⟨2,30,true⟩, ⟨28,30,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q037

namespace Q038

def coreRows : Rows := [516, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 500]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 2, 11], [11, 11, 11, 3, 4, 5, 6, 7, 8, 9, 11, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 2, 2], [0, 0, 0, 3, 4, 5, 6, 7, 8, 9, 0, 0]]⟩,
  ⟨[0, 1, 3, 8, 9, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 8, 1, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 8, 1, 3, 11], [1, 1, 2, 1, 4, 5, 6, 7, 8, 1, 1, 11], [8, 8, 2, 8, 4, 5, 6, 7, 8, 8, 8, 11], [11, 11, 2, 11, 4, 5, 6, 7, 11, 11, 11, 11], [2, 2, 2, 2, 4, 5, 6, 7, 2, 2, 2, 2], [0, 0, 0, 0, 4, 5, 6, 7, 0, 0, 0, 0]]⟩,
  ⟨[1, 4, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 11, 2, 3, 11, 5, 6, 7, 8, 9, 10, 11], [0, 2, 2, 3, 2, 5, 6, 7, 8, 9, 10, 2], [0, 0, 0, 3, 0, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[1, 5, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 11, 2, 3, 4, 11, 6, 7, 8, 9, 10, 11], [0, 2, 2, 3, 4, 2, 6, 7, 8, 9, 10, 2], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[1, 6, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 11, 2, 3, 4, 5, 11, 7, 8, 9, 10, 11], [0, 2, 2, 3, 4, 5, 2, 7, 8, 9, 10, 2], [0, 0, 0, 3, 4, 5, 0, 7, 8, 9, 10, 0]]⟩,
  ⟨[1, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 11, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [0, 2, 2, 3, 4, 5, 6, 2, 8, 9, 10, 2], [0, 0, 0, 3, 4, 5, 6, 0, 8, 9, 10, 0]]⟩]
def tips : Fin 6 → Fin 12 := ![2, 4, 5, 6, 7, 8]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16],11,[2, 1, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[2, 1, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[2, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[2, 1, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[2, 1, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[4, 1, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[4, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[4, 1, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[4, 1, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[5, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 1, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[5, 1, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 1, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[6, 1, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 1, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256]]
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

def faces : Faces := [1, 2, 4, 5, 6, 8, 10, 16, 18, 32, 34, 64, 66, 128, 130, 256, 258, 512, 513, 514, 1024, 1028, 1032, 2048, 2052, 2064, 2080, 2112, 2176, 2304]
def subdivision : Rows := [262152, 611664, 18874392, 0, 0, 4194368, 0, 33554688, 0, 67109888, 0, 134221824, 0, 268451840, 0, 536936448, 0, 786432, 0, 0, 6291456, 0, 0, 1056964608, 0, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[5, 2112, 130, 2176, 2080, 2304, 1028, 6], [⟨0,3,true⟩, ⟨3,2,false⟩, ⟨9,26,true⟩, ⟨11,27,true⟩, ⟨15,29,true⟩, ⟨20,21,true⟩, ⟨21,2,false⟩, ⟨2,4,true⟩, ⟨4,1,false⟩, ⟨1,14,true⟩, ⟨14,13,false⟩, ⟨13,28,true⟩, ⟨26,23,false⟩, ⟨27,23,false⟩, ⟨28,23,false⟩, ⟨23,29,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[2052, 1032, 10, 513, 66, 2064, 18, 514, 258, 34], [⟨0,18,true⟩, ⟨2,24,true⟩, ⟨9,10,true⟩, ⟨10,1,false⟩, ⟨11,12,true⟩, ⟨12,1,false⟩, ⟨15,16,true⟩, ⟨16,1,false⟩, ⟨18,17,false⟩, ⟨17,19,true⟩, ⟨19,1,false⟩, ⟨20,22,true⟩, ⟨22,5,false⟩, ⟨5,6,true⟩, ⟨6,1,false⟩, ⟨1,8,true⟩, ⟨8,7,false⟩, ⟨7,25,true⟩, ⟨24,23,false⟩, ⟨23,25,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q038

namespace Q039

def coreRows : Rows := [528, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 500]
theorem coreOrder : StrictOrder 12 coreRows := orderCheck_sound (by decide +kernel)
def cover : List CategoricalPiece := [⟨[0, 1, 2, 9, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 2, 3, 4, 5, 6, 7, 8, 1, 10, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 2, 10, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 2, 2, 11], [11, 11, 11, 3, 4, 5, 6, 7, 8, 11, 11, 11], [4, 4, 4, 3, 4, 5, 6, 7, 8, 4, 4, 4], [0, 0, 0, 3, 0, 5, 6, 7, 8, 0, 0, 0]]⟩,
  ⟨[1, 3, 8, 10, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 3, 11], [0, 1, 2, 1, 4, 5, 6, 7, 8, 9, 1, 11], [0, 8, 2, 8, 4, 5, 6, 7, 8, 9, 8, 11], [0, 11, 2, 11, 4, 5, 6, 7, 11, 9, 11, 11], [0, 4, 2, 4, 4, 5, 6, 7, 4, 9, 4, 4], [0, 0, 2, 0, 0, 5, 6, 7, 0, 9, 0, 0]]⟩,
  ⟨[0, 1, 4, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 11, 5, 6, 7, 8, 9, 10, 11], [4, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 4], [0, 0, 2, 3, 0, 5, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[1, 5, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 11, 2, 3, 4, 11, 6, 7, 8, 9, 10, 11], [0, 4, 2, 3, 4, 4, 6, 7, 8, 9, 10, 4], [0, 0, 2, 3, 0, 0, 6, 7, 8, 9, 10, 0]]⟩,
  ⟨[1, 6, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 11, 2, 3, 4, 5, 11, 7, 8, 9, 10, 11], [0, 4, 2, 3, 4, 5, 4, 7, 8, 9, 10, 4], [0, 0, 2, 3, 0, 5, 0, 7, 8, 9, 10, 0]]⟩,
  ⟨[1, 7, 11],[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 11, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [0, 4, 2, 3, 4, 5, 6, 4, 8, 9, 10, 4], [0, 0, 2, 3, 0, 5, 6, 0, 8, 9, 10, 0]]⟩]
def tips : Fin 6 → Fin 12 := ![2, 4, 5, 6, 7, 8]
def table : List (CycleWitness 12) := [⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16],11,[2, 1, 4]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[2, 1, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[2, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[2, 1, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[2, 1, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32],11,[4, 1, 5]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[4, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[4, 1, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[4, 1, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64],11,[5, 1, 6]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[5, 1, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[5, 1, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128],11,[6, 1, 7]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[6, 1, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256],11,[7, 1, 8]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩, ⟨[],0,[]⟩]
def weights : List Rows := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256]]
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

def faces : Faces := [1, 2, 4, 6, 8, 10, 16, 17, 18, 32, 34, 64, 66, 128, 130, 256, 258, 512, 513, 514, 1024, 1028, 1032, 2048, 2052, 2064, 2080, 2112, 2176, 2304]
def subdivision : Rows := [262272, 611624, 18874376, 0, 4194336, 0, 33554816, 0, 0, 67109888, 0, 134221824, 0, 268451840, 0, 536936448, 0, 786432, 0, 0, 6291456, 0, 0, 1056964608, 0, 0, 0, 0, 0, 0]
def chart0 : SubdivisionBeatChart := ⟨[6, 2112, 130, 2176, 2080, 2304, 1028, 10, 514], [⟨4,5,true⟩, ⟨5,1,false⟩, ⟨9,26,true⟩, ⟨11,27,true⟩, ⟨15,29,true⟩, ⟨17,19,true⟩, ⟨19,1,false⟩, ⟨20,21,true⟩, ⟨21,2,false⟩, ⟨2,3,true⟩, ⟨3,1,false⟩, ⟨1,14,true⟩, ⟨14,13,false⟩, ⟨13,28,true⟩, ⟨26,23,false⟩, ⟨27,23,false⟩, ⟨28,23,false⟩, ⟨23,29,true⟩]⟩
def chart1 : SubdivisionBeatChart := ⟨[2052, 1032, 17, 513, 66, 2064, 18, 258, 34, 10], [⟨2,24,true⟩, ⟨9,10,true⟩, ⟨10,1,false⟩, ⟨11,12,true⟩, ⟨12,1,false⟩, ⟨15,16,true⟩, ⟨16,1,false⟩, ⟨17,18,true⟩, ⟨18,0,false⟩, ⟨0,7,true⟩, ⟨7,6,false⟩, ⟨20,22,true⟩, ⟨22,4,false⟩, ⟨4,5,true⟩, ⟨5,1,false⟩, ⟨1,8,true⟩, ⟨8,6,false⟩, ⟨6,25,true⟩, ⟨24,23,false⟩, ⟨23,25,true⟩]⟩

theorem first_cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder coreOrder) 1)) 2 :=
  checkFirstSubdivisionBeatCover_sound coreOrder (faces := faces) (sd := subdivision)
    (a := chart0) (b := chart1) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profile : OrderCategoryDepthAt (CategoryOrder coreOrder) 2 2 6 1 :=
  WeakTwoDeepStarDrops.depthOne_of_cover coreOrder (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ordinary first_cover
#print axioms profile

end Q039

end ThirteenShallowEightLowerTargets.LowerCores
