module

public import ThirteenTenCoreFinalSupport
public import ThirteenTwinCanonicalRoutes
public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace ThirteenTenCore.FinalRoutes.TwinPrepared

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace C158

def base : Rows := [4092, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 508]
def entries : List RouteWitness := []
def ups : List (Fin 12 × Fin 12) := []
def downs : List (Fin 12 × Fin 12) := [(10, 0), (11, 0)]
theorem ups_checked : upPairs base = ups := by decide +kernel
theorem downs_checked : downPairs base = downs := by decide +kernel
theorem verified : entries.all RouteWitness.verified = true := by decide +kernel
theorem resolved : entries.all (fun x => models.contains x.model) = true := by decide +kernel

def m00Block00 : List DownUpDescriptor := [⟨1,0⟩, ⟨1,4⟩, ⟨1,12⟩, ⟨1,28⟩, ⟨1,32⟩, ⟨1,36⟩, ⟨1,44⟩, ⟨1,60⟩, ⟨1,96⟩, ⟨1,100⟩, ⟨1,108⟩, ⟨1,124⟩, ⟨1,224⟩, ⟨1,228⟩, ⟨1,236⟩, ⟨1,252⟩, ⟨1,480⟩, ⟨1,484⟩, ⟨1,492⟩, ⟨1,508⟩, ⟨1,512⟩, ⟨1,516⟩, ⟨1,524⟩, ⟨1,540⟩]
theorem m00Block00_checked : checkPreparedRoutes base 0 entries m00Block00 = true := by decide +kernel
def m00Block01 : List DownUpDescriptor := [⟨1,544⟩, ⟨1,548⟩, ⟨1,556⟩, ⟨1,572⟩, ⟨1,608⟩, ⟨1,612⟩, ⟨1,620⟩, ⟨1,636⟩, ⟨1,736⟩, ⟨1,740⟩, ⟨1,748⟩, ⟨1,764⟩, ⟨1,992⟩, ⟨1,996⟩, ⟨1,1004⟩, ⟨1,1020⟩, ⟨1,1052⟩, ⟨1,1084⟩, ⟨1,1148⟩, ⟨1,1276⟩, ⟨1,1532⟩, ⟨1,1564⟩, ⟨1,1596⟩, ⟨1,1660⟩]
theorem m00Block01_checked : checkPreparedRoutes base 0 entries m00Block01 = true := by decide +kernel
def m00Block02 : List DownUpDescriptor := [⟨1,1788⟩, ⟨1,2044⟩, ⟨1,2556⟩, ⟨1,3068⟩, ⟨1,3580⟩, ⟨1,4092⟩, ⟨0,4093⟩]
theorem m00Block02_checked : checkPreparedRoutes base 0 entries m00Block02 = true := by decide +kernel
def m00 : List DownUpDescriptor := m00Block00 ++ m00Block01 ++ m00Block02
def m00_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (5, 6), (6, 7), (7, 8)]
theorem m00_twins_checked : m00_twins.all (fun p => decide (usefulTwinPair base 0 p)) = true := by decide +kernel
theorem m00_proposals : canonicalProposalBank base ups downs 0 m00_twins = m00 := by decide +kernel
theorem m00_covered : checkPreparedRoutes base 0 entries m00 = true :=
  by simp only [m00,checkPreparedRoutes_append,m00Block00_checked,m00Block01_checked,m00Block02_checked,Bool.and_self]

def m01 : List DownUpDescriptor := []
def m01_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (5, 6), (6, 7), (7, 8)]
theorem m01_twins_checked : m01_twins.all (fun p => decide (usefulTwinPair base 1 p)) = true := by decide +kernel
theorem m01_proposals : canonicalProposalBank base ups downs 1 m01_twins = m01 := by decide +kernel
theorem m01_covered : checkPreparedRoutes base 1 entries m01 = true :=
  rfl

def m02 : List DownUpDescriptor := []
def m02_twins : List (Fin 12 × Fin 12) := [(3, 4), (5, 6), (6, 7), (7, 8)]
theorem m02_twins_checked : m02_twins.all (fun p => decide (usefulTwinPair base 2 p)) = true := by decide +kernel
theorem m02_proposals : canonicalProposalBank base ups downs 2 m02_twins = m02 := by decide +kernel
theorem m02_covered : checkPreparedRoutes base 2 entries m02 = true :=
  rfl

def m03 : List DownUpDescriptor := []
def m03_twins : List (Fin 12 × Fin 12) := [(2, 4), (5, 6), (6, 7), (7, 8)]
theorem m03_twins_checked : m03_twins.all (fun p => decide (usefulTwinPair base 3 p)) = true := by decide +kernel
theorem m03_proposals : canonicalProposalBank base ups downs 3 m03_twins = m03 := by decide +kernel
theorem m03_covered : checkPreparedRoutes base 3 entries m03 = true :=
  rfl

def m04 : List DownUpDescriptor := []
def m04_twins : List (Fin 12 × Fin 12) := [(2, 3), (5, 6), (6, 7), (7, 8)]
theorem m04_twins_checked : m04_twins.all (fun p => decide (usefulTwinPair base 4 p)) = true := by decide +kernel
theorem m04_proposals : canonicalProposalBank base ups downs 4 m04_twins = m04 := by decide +kernel
theorem m04_covered : checkPreparedRoutes base 4 entries m04 = true :=
  rfl

def m05 : List DownUpDescriptor := []
def m05_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (6, 7), (7, 8)]
theorem m05_twins_checked : m05_twins.all (fun p => decide (usefulTwinPair base 5 p)) = true := by decide +kernel
theorem m05_proposals : canonicalProposalBank base ups downs 5 m05_twins = m05 := by decide +kernel
theorem m05_covered : checkPreparedRoutes base 5 entries m05 = true :=
  rfl

def m06 : List DownUpDescriptor := []
def m06_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (5, 7), (7, 8)]
theorem m06_twins_checked : m06_twins.all (fun p => decide (usefulTwinPair base 6 p)) = true := by decide +kernel
theorem m06_proposals : canonicalProposalBank base ups downs 6 m06_twins = m06 := by decide +kernel
theorem m06_covered : checkPreparedRoutes base 6 entries m06 = true :=
  rfl

def m07 : List DownUpDescriptor := []
def m07_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (5, 6), (6, 8)]
theorem m07_twins_checked : m07_twins.all (fun p => decide (usefulTwinPair base 7 p)) = true := by decide +kernel
theorem m07_proposals : canonicalProposalBank base ups downs 7 m07_twins = m07 := by decide +kernel
theorem m07_covered : checkPreparedRoutes base 7 entries m07 = true :=
  rfl

def m08 : List DownUpDescriptor := []
def m08_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (5, 6), (6, 7)]
theorem m08_twins_checked : m08_twins.all (fun p => decide (usefulTwinPair base 8 p)) = true := by decide +kernel
theorem m08_proposals : canonicalProposalBank base ups downs 8 m08_twins = m08 := by decide +kernel
theorem m08_covered : checkPreparedRoutes base 8 entries m08 = true :=
  rfl

def m09 : List DownUpDescriptor := []
def m09_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (5, 6), (6, 7), (7, 8)]
theorem m09_twins_checked : m09_twins.all (fun p => decide (usefulTwinPair base 9 p)) = true := by decide +kernel
theorem m09_proposals : canonicalProposalBank base ups downs 9 m09_twins = m09 := by decide +kernel
theorem m09_covered : checkPreparedRoutes base 9 entries m09 = true :=
  rfl

def m10 : List DownUpDescriptor := []
def m10_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (5, 6), (6, 7), (7, 8)]
theorem m10_twins_checked : m10_twins.all (fun p => decide (usefulTwinPair base 10 p)) = true := by decide +kernel
theorem m10_proposals : canonicalProposalBank base ups downs 10 m10_twins = m10 := by decide +kernel
theorem m10_covered : checkPreparedRoutes base 10 entries m10 = true :=
  rfl

def m11 : List DownUpDescriptor := []
def m11_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (5, 6), (6, 7), (7, 8)]
theorem m11_twins_checked : m11_twins.all (fun p => decide (usefulTwinPair base 11 p)) = true := by decide +kernel
theorem m11_proposals : canonicalProposalBank base ups downs 11 m11_twins = m11 := by decide +kernel
theorem m11_covered : checkPreparedRoutes base 11 entries m11 = true :=
  rfl

theorem exact_scan {mark : Fin 12} {raw : Rows}
    (found : raw ∈ prunedMarkedRows base mark) (twinSorted : twinCanonicalRow base mark raw) : Disposition mark raw := by
  apply outcome verified resolved
  fin_cases mark
  · exact checked_canonical_routes_sound ups_checked downs_checked m00_twins_checked m00_proposals m00_covered found twinSorted
  · exact checked_canonical_routes_sound ups_checked downs_checked m01_twins_checked m01_proposals m01_covered found twinSorted
  · exact checked_canonical_routes_sound ups_checked downs_checked m02_twins_checked m02_proposals m02_covered found twinSorted
  · exact checked_canonical_routes_sound ups_checked downs_checked m03_twins_checked m03_proposals m03_covered found twinSorted
  · exact checked_canonical_routes_sound ups_checked downs_checked m04_twins_checked m04_proposals m04_covered found twinSorted
  · exact checked_canonical_routes_sound ups_checked downs_checked m05_twins_checked m05_proposals m05_covered found twinSorted
  · exact checked_canonical_routes_sound ups_checked downs_checked m06_twins_checked m06_proposals m06_covered found twinSorted
  · exact checked_canonical_routes_sound ups_checked downs_checked m07_twins_checked m07_proposals m07_covered found twinSorted
  · exact checked_canonical_routes_sound ups_checked downs_checked m08_twins_checked m08_proposals m08_covered found twinSorted
  · exact checked_canonical_routes_sound ups_checked downs_checked m09_twins_checked m09_proposals m09_covered found twinSorted
  · exact checked_canonical_routes_sound ups_checked downs_checked m10_twins_checked m10_proposals m10_covered found twinSorted
  · exact checked_canonical_routes_sound ups_checked downs_checked m11_twins_checked m11_proposals m11_covered found twinSorted

#print axioms exact_scan

end C158

namespace C159

def base : Rows := [4092, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992]
def entries : List RouteWitness := [⟨[8188, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 528],0,[36, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 4093],[12, 1, 3, 4, 2, 6, 7, 8, 9, 5, 10, 11, 0]⟩, ⟨[8188, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 520],0,[36, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 4093],[12, 1, 3, 2, 4, 6, 7, 8, 9, 5, 10, 11, 0]⟩, ⟨[8188, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 516],0,[36, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 4093],[12, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11, 0]⟩, ⟨[8188, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 272],0,[36, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 4093],[12, 1, 3, 4, 2, 6, 7, 8, 5, 9, 10, 11, 0]⟩, ⟨[8188, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 264],0,[36, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 4093],[12, 1, 3, 2, 4, 6, 7, 8, 5, 9, 10, 11, 0]⟩, ⟨[8188, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 260],0,[36, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 4093],[12, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11, 0]⟩, ⟨[8188, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 144],0,[36, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 4093],[12, 1, 3, 4, 2, 6, 7, 5, 8, 9, 10, 11, 0]⟩, ⟨[8188, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 136],0,[36, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 4093],[12, 1, 3, 2, 4, 6, 7, 5, 8, 9, 10, 11, 0]⟩, ⟨[8188, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 132],0,[36, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 4093],[12, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11, 0]⟩, ⟨[8188, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 80],0,[36, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 4093],[12, 1, 3, 4, 2, 6, 5, 7, 8, 9, 10, 11, 0]⟩, ⟨[8188, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 72],0,[36, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 4093],[12, 1, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11, 0]⟩, ⟨[8188, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 68],0,[36, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 4093],[12, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 0]⟩, ⟨[8188, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 48],0,[36, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 4093],[12, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[8188, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 40],0,[36, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 4093],[12, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[8188, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 36],0,[36, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 4093],[12, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩]
def ups : List (Fin 12 × Fin 12) := []
def downs : List (Fin 12 × Fin 12) := [(10, 0), (11, 0)]
theorem ups_checked : upPairs base = ups := by decide +kernel
theorem downs_checked : downPairs base = downs := by decide +kernel
theorem verified : entries.all RouteWitness.verified = true := by decide +kernel
theorem resolved : entries.all (fun x => models.contains x.model) = true := by decide +kernel

def m00Block00 : List DownUpDescriptor := [⟨1,0⟩, ⟨1,4⟩, ⟨1,12⟩, ⟨1,28⟩, ⟨1,32⟩, ⟨1,36⟩, ⟨1,44⟩, ⟨1,60⟩, ⟨1,96⟩, ⟨1,100⟩, ⟨1,108⟩, ⟨1,124⟩, ⟨1,224⟩, ⟨1,228⟩, ⟨1,236⟩, ⟨1,252⟩, ⟨1,480⟩, ⟨1,484⟩, ⟨1,492⟩, ⟨1,508⟩, ⟨1,992⟩, ⟨1,996⟩, ⟨1,1004⟩, ⟨1,1020⟩]
theorem m00Block00_checked : checkPreparedRoutes base 0 entries m00Block00 = true := by decide +kernel
def m00Block01 : List DownUpDescriptor := [⟨1,1052⟩, ⟨1,1084⟩, ⟨1,1148⟩, ⟨1,1276⟩, ⟨1,1532⟩, ⟨1,2044⟩, ⟨1,3040⟩, ⟨1,3044⟩, ⟨1,3052⟩, ⟨1,3068⟩, ⟨1,4092⟩, ⟨0,4093⟩]
theorem m00Block01_checked : checkPreparedRoutes base 0 entries m00Block01 = true := by decide +kernel
def m00 : List DownUpDescriptor := m00Block00 ++ m00Block01
def m00_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (5, 6), (6, 7), (7, 8), (8, 9)]
theorem m00_twins_checked : m00_twins.all (fun p => decide (usefulTwinPair base 0 p)) = true := by decide +kernel
theorem m00_proposals : canonicalProposalBank base ups downs 0 m00_twins = m00 := by decide +kernel
theorem m00_covered : checkPreparedRoutes base 0 entries m00 = true :=
  by simp only [m00,checkPreparedRoutes_append,m00Block00_checked,m00Block01_checked,Bool.and_self]

def m01 : List DownUpDescriptor := []
def m01_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (5, 6), (6, 7), (7, 8), (8, 9)]
theorem m01_twins_checked : m01_twins.all (fun p => decide (usefulTwinPair base 1 p)) = true := by decide +kernel
theorem m01_proposals : canonicalProposalBank base ups downs 1 m01_twins = m01 := by decide +kernel
theorem m01_covered : checkPreparedRoutes base 1 entries m01 = true :=
  rfl

def m02 : List DownUpDescriptor := []
def m02_twins : List (Fin 12 × Fin 12) := [(3, 4), (5, 6), (6, 7), (7, 8), (8, 9)]
theorem m02_twins_checked : m02_twins.all (fun p => decide (usefulTwinPair base 2 p)) = true := by decide +kernel
theorem m02_proposals : canonicalProposalBank base ups downs 2 m02_twins = m02 := by decide +kernel
theorem m02_covered : checkPreparedRoutes base 2 entries m02 = true :=
  rfl

def m03 : List DownUpDescriptor := []
def m03_twins : List (Fin 12 × Fin 12) := [(2, 4), (5, 6), (6, 7), (7, 8), (8, 9)]
theorem m03_twins_checked : m03_twins.all (fun p => decide (usefulTwinPair base 3 p)) = true := by decide +kernel
theorem m03_proposals : canonicalProposalBank base ups downs 3 m03_twins = m03 := by decide +kernel
theorem m03_covered : checkPreparedRoutes base 3 entries m03 = true :=
  rfl

def m04 : List DownUpDescriptor := []
def m04_twins : List (Fin 12 × Fin 12) := [(2, 3), (5, 6), (6, 7), (7, 8), (8, 9)]
theorem m04_twins_checked : m04_twins.all (fun p => decide (usefulTwinPair base 4 p)) = true := by decide +kernel
theorem m04_proposals : canonicalProposalBank base ups downs 4 m04_twins = m04 := by decide +kernel
theorem m04_covered : checkPreparedRoutes base 4 entries m04 = true :=
  rfl

def m05 : List DownUpDescriptor := []
def m05_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (6, 7), (7, 8), (8, 9)]
theorem m05_twins_checked : m05_twins.all (fun p => decide (usefulTwinPair base 5 p)) = true := by decide +kernel
theorem m05_proposals : canonicalProposalBank base ups downs 5 m05_twins = m05 := by decide +kernel
theorem m05_covered : checkPreparedRoutes base 5 entries m05 = true :=
  rfl

def m06 : List DownUpDescriptor := []
def m06_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (5, 7), (7, 8), (8, 9)]
theorem m06_twins_checked : m06_twins.all (fun p => decide (usefulTwinPair base 6 p)) = true := by decide +kernel
theorem m06_proposals : canonicalProposalBank base ups downs 6 m06_twins = m06 := by decide +kernel
theorem m06_covered : checkPreparedRoutes base 6 entries m06 = true :=
  rfl

def m07 : List DownUpDescriptor := []
def m07_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (5, 6), (6, 8), (8, 9)]
theorem m07_twins_checked : m07_twins.all (fun p => decide (usefulTwinPair base 7 p)) = true := by decide +kernel
theorem m07_proposals : canonicalProposalBank base ups downs 7 m07_twins = m07 := by decide +kernel
theorem m07_covered : checkPreparedRoutes base 7 entries m07 = true :=
  rfl

def m08 : List DownUpDescriptor := []
def m08_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (5, 6), (6, 7), (7, 9)]
theorem m08_twins_checked : m08_twins.all (fun p => decide (usefulTwinPair base 8 p)) = true := by decide +kernel
theorem m08_proposals : canonicalProposalBank base ups downs 8 m08_twins = m08 := by decide +kernel
theorem m08_covered : checkPreparedRoutes base 8 entries m08 = true :=
  rfl

def m09 : List DownUpDescriptor := []
def m09_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (5, 6), (6, 7), (7, 8)]
theorem m09_twins_checked : m09_twins.all (fun p => decide (usefulTwinPair base 9 p)) = true := by decide +kernel
theorem m09_proposals : canonicalProposalBank base ups downs 9 m09_twins = m09 := by decide +kernel
theorem m09_covered : checkPreparedRoutes base 9 entries m09 = true :=
  rfl

def m10 : List DownUpDescriptor := []
def m10_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (5, 6), (6, 7), (7, 8), (8, 9)]
theorem m10_twins_checked : m10_twins.all (fun p => decide (usefulTwinPair base 10 p)) = true := by decide +kernel
theorem m10_proposals : canonicalProposalBank base ups downs 10 m10_twins = m10 := by decide +kernel
theorem m10_covered : checkPreparedRoutes base 10 entries m10 = true :=
  rfl

def m11 : List DownUpDescriptor := []
def m11_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (5, 6), (6, 7), (7, 8), (8, 9)]
theorem m11_twins_checked : m11_twins.all (fun p => decide (usefulTwinPair base 11 p)) = true := by decide +kernel
theorem m11_proposals : canonicalProposalBank base ups downs 11 m11_twins = m11 := by decide +kernel
theorem m11_covered : checkPreparedRoutes base 11 entries m11 = true :=
  rfl

theorem exact_scan {mark : Fin 12} {raw : Rows}
    (found : raw ∈ prunedMarkedRows base mark) (twinSorted : twinCanonicalRow base mark raw) : Disposition mark raw := by
  apply outcome verified resolved
  fin_cases mark
  · exact checked_canonical_routes_sound ups_checked downs_checked m00_twins_checked m00_proposals m00_covered found twinSorted
  · exact checked_canonical_routes_sound ups_checked downs_checked m01_twins_checked m01_proposals m01_covered found twinSorted
  · exact checked_canonical_routes_sound ups_checked downs_checked m02_twins_checked m02_proposals m02_covered found twinSorted
  · exact checked_canonical_routes_sound ups_checked downs_checked m03_twins_checked m03_proposals m03_covered found twinSorted
  · exact checked_canonical_routes_sound ups_checked downs_checked m04_twins_checked m04_proposals m04_covered found twinSorted
  · exact checked_canonical_routes_sound ups_checked downs_checked m05_twins_checked m05_proposals m05_covered found twinSorted
  · exact checked_canonical_routes_sound ups_checked downs_checked m06_twins_checked m06_proposals m06_covered found twinSorted
  · exact checked_canonical_routes_sound ups_checked downs_checked m07_twins_checked m07_proposals m07_covered found twinSorted
  · exact checked_canonical_routes_sound ups_checked downs_checked m08_twins_checked m08_proposals m08_covered found twinSorted
  · exact checked_canonical_routes_sound ups_checked downs_checked m09_twins_checked m09_proposals m09_covered found twinSorted
  · exact checked_canonical_routes_sound ups_checked downs_checked m10_twins_checked m10_proposals m10_covered found twinSorted
  · exact checked_canonical_routes_sound ups_checked downs_checked m11_twins_checked m11_proposals m11_covered found twinSorted

#print axioms exact_scan

end C159

end ThirteenTenCore.FinalRoutes.TwinPrepared
