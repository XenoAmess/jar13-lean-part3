module

public import FiniteTopologyR490FloorUpperBranches
public import FiniteTopologyTwelveDeepSixFourSeedRoster

@[expose] public section
set_option maxRecDepth 50000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
open Topology WeakDeletionLevelLayouts R490FloorChecks WeakDeletionMaskedBeat
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)


def firstBank : List Rows := [
  [768, 768, 1008, 1008, 0, 0, 0, 0, 0, 0],
  [768, 896, 1008, 1008, 0, 0, 0, 0, 0, 0],
  [768, 960, 1008, 1008, 0, 0, 0, 0, 0, 0],
  [520, 1008, 1016, 0, 0, 0, 0, 0, 0, 0],
  [776, 1008, 1016, 0, 0, 0, 0, 0, 0, 0],
  [544, 960, 1008, 1008, 0, 0, 0, 0, 0, 0],
  [48, 960, 1008, 1008, 0, 0, 0, 0, 0, 0],
  [48, 976, 992, 1008, 0, 0, 0, 0, 0, 0],
  [576, 896, 1008, 1008, 0, 0, 0, 0, 0, 0],
  [832, 896, 1008, 1008, 0, 0, 0, 0, 0, 0],
  [96, 896, 1008, 1008, 0, 0, 0, 0, 0, 0],
  [608, 896, 1008, 1008, 0, 0, 0, 0, 0, 0],
  [112, 896, 1008, 1008, 0, 0, 0, 0, 0, 0],
  [112, 912, 992, 1008, 0, 0, 0, 0, 0, 0],
  [112, 944, 976, 992, 0, 0, 0, 0, 0, 0],
  [640, 768, 1008, 1008, 0, 0, 0, 0, 0, 0],
  [896, 896, 1008, 1008, 0, 0, 0, 0, 0, 0],
  [904, 1008, 1016, 0, 0, 0, 0, 0, 0, 0],
  [192, 768, 1008, 1008, 0, 0, 0, 0, 0, 0],
  [960, 1016, 1016, 768, 0, 0, 0, 0, 0, 0],
  [960, 1016, 1016, 896, 0, 0, 0, 0, 0, 0],
  [960, 1016, 1016, 960, 0, 0, 0, 0, 0, 0],
  [968, 1008, 1016, 0, 0, 0, 0, 0, 0, 0],
  [968, 1008, 1016, 768, 0, 0, 0, 0, 0, 0],
  [968, 1008, 1016, 896, 0, 0, 0, 0, 0, 0],
  [984, 1000, 1008, 0, 0, 0, 0, 0, 0, 0],
  [992, 1016, 1016, 768, 0, 0, 0, 0, 0, 0],
  [992, 1016, 1016, 896, 0, 0, 0, 0, 0, 0],
  [992, 1016, 1016, 960, 0, 0, 0, 0, 0, 0],
  [992, 1016, 1016, 992, 0, 0, 0, 0, 0, 0],
  [1000, 1008, 1016, 768, 0, 0, 0, 0, 0, 0],
  [1000, 1008, 1016, 896, 0, 0, 0, 0, 0, 0],
  [1000, 1008, 1016, 960, 0, 0, 0, 0, 0, 0],
  [240, 816, 960, 1008, 0, 0, 0, 0, 0, 0],
  [240, 816, 976, 992, 0, 0, 0, 0, 0, 0],
  [1008, 1000, 1016, 768, 0, 0, 0, 0, 0, 0],
  [1008, 1000, 1016, 896, 0, 0, 0, 0, 0, 0],
  [1008, 1000, 1016, 960, 0, 0, 0, 0, 0, 0],
  [1008, 1016, 1016, 896, 0, 0, 0, 0, 0, 0],
  [1008, 1016, 1016, 960, 0, 0, 0, 0, 0, 0],
  [1008, 1016, 1016, 992, 0, 0, 0, 0, 0, 0],
  [1020, 1020, 768, 768, 0, 0, 0, 0, 0, 0],
  [1020, 1020, 896, 896, 0, 0, 0, 0, 0, 0],
  [1020, 1020, 960, 960, 0, 0, 0, 0, 0, 0],
  [1020, 1020, 992, 992, 0, 0, 0, 0, 0, 0],
  [1020, 1020, 1008, 1008, 0, 0, 0, 0, 0, 0],
  [768, 1016, 1016, 768, 0, 0, 0, 0, 0, 0],
  [1016, 768, 1016, 768, 0, 0, 0, 0, 0, 0],
  [1016, 1016, 768, 768, 0, 0, 0, 0, 0, 0],
  [896, 1016, 1016, 768, 0, 0, 0, 0, 0, 0],
  [1016, 896, 1016, 768, 0, 0, 0, 0, 0, 0],
  [1016, 1016, 896, 768, 0, 0, 0, 0, 0, 0],
  [896, 1016, 1016, 896, 0, 0, 0, 0, 0, 0],
  [1016, 896, 1016, 896, 0, 0, 0, 0, 0, 0],
  [1016, 1016, 896, 896, 0, 0, 0, 0, 0, 0],
  [904, 1008, 1016, 768, 0, 0, 0, 0, 0, 0],
  [904, 1016, 1008, 768, 0, 0, 0, 0, 0, 0],
  [1008, 904, 1016, 768, 0, 0, 0, 0, 0, 0],
  [1008, 1016, 904, 768, 0, 0, 0, 0, 0, 0],
  [1016, 904, 1008, 768, 0, 0, 0, 0, 0, 0],
  [1016, 1008, 904, 768, 0, 0, 0, 0, 0, 0]
]
def smallBank : List Rows := [
  [816, 816, 960, 960, 0, 0, 0, 0, 0, 0],
  [912, 912, 992, 992, 0, 0, 0, 0, 0, 0],
  [976, 976, 992, 992, 0, 0, 0, 0, 0, 0],
  [816, 960, 816, 960, 0, 0, 0, 0, 0, 0],
  [976, 992, 976, 992, 0, 0, 0, 0, 0, 0],
  [960, 816, 816, 960, 0, 0, 0, 0, 0, 0],
  [992, 976, 976, 992, 0, 0, 0, 0, 0, 0],
  [528, 528, 992, 992, 0, 0, 0, 0, 0, 0],
  [560, 560, 960, 960, 0, 0, 0, 0, 0, 0],
  [784, 784, 992, 992, 0, 0, 0, 0, 0, 0],
  [120, 920, 992, 0, 0, 0, 0, 0, 0, 0],
  [632, 920, 992, 0, 0, 0, 0, 0, 0, 0],
  [120, 904, 1008, 0, 0, 0, 0, 0, 0, 0],
  [56, 968, 1008, 0, 0, 0, 0, 0, 0, 0],
  [568, 968, 1008, 0, 0, 0, 0, 0, 0, 0],
  [824, 968, 1008, 0, 0, 0, 0, 0, 0, 0],
  [24, 1000, 1008, 0, 0, 0, 0, 0, 0, 0],
  [536, 1000, 1008, 0, 0, 0, 0, 0, 0, 0],
  [792, 1000, 1008, 0, 0, 0, 0, 0, 0, 0],
  [920, 1000, 1008, 0, 0, 0, 0, 0, 0, 0],
  [56, 960, 1016, 0, 0, 0, 0, 0, 0, 0],
  [568, 960, 1016, 0, 0, 0, 0, 0, 0, 0],
  [24, 992, 1016, 0, 0, 0, 0, 0, 0, 0],
  [536, 992, 1016, 0, 0, 0, 0, 0, 0, 0],
  [792, 992, 1016, 0, 0, 0, 0, 0, 0, 0],
  [920, 992, 1016, 0, 0, 0, 0, 0, 0, 0]
]
def largeBank : List Rows := [
  [768, 1016, 1016, 0, 0, 0, 0, 0, 0, 0],
  [896, 1016, 1016, 0, 0, 0, 0, 0, 0, 0],
  [960, 1016, 1016, 0, 0, 0, 0, 0, 0, 0],
  [992, 1016, 1016, 0, 0, 0, 0, 0, 0, 0],
  [1008, 1016, 1016, 0, 0, 0, 0, 0, 0, 0],
  [1016, 1016, 1016, 0, 0, 0, 0, 0, 0, 0]
]

def bank := seeds ++ firstBank ++ smallBank ++ largeBank

theorem large_floor_checked : largeBank.all (branchFloorCheckFast 10 7) = true := by
  decide +kernel

theorem large_excludes {r : Rows} (h : r ∈ largeBank) (ord : StrictOrder 10 r) :
    ¬ HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) 6 := by
  intro cat
  have yes := List.all_eq_true.mp large_floor_checked _ h
  rw [branchFloorCheckFast_eq] at yes
  exact (by decide : ¬ (7 ≤ 6)) (branchFloorCheck_sound ord yes cat.1)

def sift (m k : Nat) (r : Rows) : Bool :=
  (!minimaDegreeSorted 10 m r || bank.contains r) ||
  (maxCount 10 r != k ||
    (List.finRange 10).any (fun v => maskedBeat (upperMasks 10 r) (lowerMasks 10 r) (fullMask 10) v)) ||
  ((decide (k = 6) && pairCheckFast 10 r) || disconnectedRow 10 r)

theorem sift_sound {m k : Nat} {r : Rows} (yes : sift m k r = true)
    (valid : coreRejected 10 m k 6 r = false) : r ∈ bank := by
  simp only [sift, pairCheckFast_eq, Bool.or_eq_true, List.contains_iff_mem] at yes
  have no : ¬ coreRejected 10 m k 6 r = true := by simp [valid]
  simp only [coreRejected, Bool.or_eq_true] at no
  tauto

def topTest (m k : Nat) (base : List Nat) (tops : List Nat) :=
  sift m k (rowsFromLowerFast 10 (base ++ tops))

def baseTest (m k : Nat) (base : List Nat) :=
  (listsNondecreasing (nextMasks base) k).all (topTest m k base)

def LayoutCovered (m t k : Nat) :=
  ∀ r ∈ layouts m t k, coreRejected 10 m k 6 r = false → r ∈ bank

theorem of_base_tests {m t k : Nat} (size : m+t+k=10)
    (tested : ∀ base ∈ prefixes m t, baseTest m k base = true) : LayoutCovered m t k := by
  intro r member valid
  obtain ⟨base, hb, tail⟩ := List.mem_flatMap.mp member
  obtain ⟨tops, ht, rfl⟩ := List.mem_map.mp tail
  have ok := List.all_eq_true.mp (tested _ hb) _ ht
  simp only [topTest, rowsFromLowerFast_eq] at ok
  rw [size] at valid ⊢
  exact sift_sound ok valid

#print axioms large_floor_checked
#print axioms large_excludes
#print axioms sift_sound
#print axioms of_base_tests
end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Seed
