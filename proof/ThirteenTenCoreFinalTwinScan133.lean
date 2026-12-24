module

public import ThirteenTenCoreFinalSupport
public import ThirteenTwinCanonicalRoutes
public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace ThirteenTenCore.FinalRoutes.TwinPrepared

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace C266

def base : Rows := [2044, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 508, 1532]
def entries : List RouteWitness := [⟨[2044, 5116, 0, 0, 0, 0, 0, 0, 0, 0, 508, 5628, 4],2,[5884, 5116, 0, 0, 0, 0, 0, 0, 4096, 0, 4348, 5628, 0],[0, 1, 12, 2, 3, 4, 5, 6, 7, 9, 10, 11, 8]⟩, ⟨[2044, 5116, 0, 0, 0, 0, 0, 0, 0, 0, 508, 5628, 8],3,[5884, 5116, 0, 0, 0, 0, 0, 0, 4096, 0, 4348, 5628, 0],[0, 1, 2, 12, 3, 4, 5, 6, 7, 9, 10, 11, 8]⟩, ⟨[2044, 5116, 0, 0, 0, 0, 0, 0, 0, 0, 508, 5628, 16],4,[5884, 5116, 0, 0, 0, 0, 0, 0, 4096, 0, 4348, 5628, 0],[0, 1, 2, 3, 12, 4, 5, 6, 7, 9, 10, 11, 8]⟩, ⟨[2044, 5116, 0, 0, 0, 0, 0, 0, 0, 0, 508, 5628, 32],5,[5884, 5116, 0, 0, 0, 0, 0, 0, 4096, 0, 4348, 5628, 0],[0, 1, 2, 3, 4, 12, 5, 6, 7, 9, 10, 11, 8]⟩, ⟨[2044, 5116, 0, 0, 0, 0, 0, 0, 0, 0, 508, 5628, 64],6,[5884, 5116, 0, 0, 0, 0, 0, 0, 4096, 0, 4348, 5628, 0],[0, 1, 2, 3, 4, 5, 12, 6, 7, 9, 10, 11, 8]⟩, ⟨[2044, 5116, 0, 0, 0, 0, 0, 0, 0, 0, 508, 5628, 128],7,[5884, 5116, 0, 0, 0, 0, 0, 0, 4096, 0, 4348, 5628, 0],[0, 1, 2, 3, 4, 5, 6, 12, 7, 9, 10, 11, 8]⟩, ⟨[2044, 5116, 0, 0, 0, 0, 0, 0, 0, 0, 508, 5628, 256],8,[5884, 5116, 0, 0, 0, 0, 0, 0, 4096, 0, 4348, 5628, 0],[0, 1, 2, 3, 4, 5, 6, 7, 12, 9, 10, 11, 8]⟩]
def ups : List (Fin 12 × Fin 12) := [(11, 10)]
def downs : List (Fin 12 × Fin 12) := []
theorem ups_checked : upPairs base = ups := by decide +kernel
theorem downs_checked : downPairs base = downs := by decide +kernel
theorem verified : entries.all RouteWitness.verified = true := by decide +kernel
theorem resolved : entries.all (fun x => models.contains x.model) = true := by decide +kernel

def m00 : List DownUpDescriptor := []
def m00_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
theorem m00_twins_checked : m00_twins.all (fun p => decide (usefulTwinPair base 0 p)) = true := by decide +kernel
theorem m00_proposals : canonicalProposalBank base ups downs 0 m00_twins = m00 := by decide +kernel
theorem m00_covered : checkPreparedRoutes base 0 entries m00 = true :=
  rfl

def m01 : List DownUpDescriptor := []
def m01_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
theorem m01_twins_checked : m01_twins.all (fun p => decide (usefulTwinPair base 1 p)) = true := by decide +kernel
theorem m01_proposals : canonicalProposalBank base ups downs 1 m01_twins = m01 := by decide +kernel
theorem m01_covered : checkPreparedRoutes base 1 entries m01 = true :=
  rfl

def m02Block00 : List DownUpDescriptor := [⟨2048,4⟩, ⟨2049,4⟩, ⟨2050,4⟩, ⟨2051,4⟩]
theorem m02Block00_checked : checkPreparedRoutes base 2 entries m02Block00 = true := by decide +kernel
def m02 : List DownUpDescriptor := m02Block00
def m02_twins : List (Fin 12 × Fin 12) := [(3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
theorem m02_twins_checked : m02_twins.all (fun p => decide (usefulTwinPair base 2 p)) = true := by decide +kernel
theorem m02_proposals : canonicalProposalBank base ups downs 2 m02_twins = m02 := by decide +kernel
theorem m02_covered : checkPreparedRoutes base 2 entries m02 = true :=
  m02Block00_checked

def m03Block00 : List DownUpDescriptor := [⟨2048,8⟩, ⟨2049,8⟩, ⟨2050,8⟩, ⟨2051,8⟩]
theorem m03Block00_checked : checkPreparedRoutes base 3 entries m03Block00 = true := by decide +kernel
def m03 : List DownUpDescriptor := m03Block00
def m03_twins : List (Fin 12 × Fin 12) := [(2, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
theorem m03_twins_checked : m03_twins.all (fun p => decide (usefulTwinPair base 3 p)) = true := by decide +kernel
theorem m03_proposals : canonicalProposalBank base ups downs 3 m03_twins = m03 := by decide +kernel
theorem m03_covered : checkPreparedRoutes base 3 entries m03 = true :=
  m03Block00_checked

def m04Block00 : List DownUpDescriptor := [⟨2048,16⟩, ⟨2049,16⟩, ⟨2050,16⟩, ⟨2051,16⟩]
theorem m04Block00_checked : checkPreparedRoutes base 4 entries m04Block00 = true := by decide +kernel
def m04 : List DownUpDescriptor := m04Block00
def m04_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 5), (5, 6), (6, 7), (7, 8)]
theorem m04_twins_checked : m04_twins.all (fun p => decide (usefulTwinPair base 4 p)) = true := by decide +kernel
theorem m04_proposals : canonicalProposalBank base ups downs 4 m04_twins = m04 := by decide +kernel
theorem m04_covered : checkPreparedRoutes base 4 entries m04 = true :=
  m04Block00_checked

def m05Block00 : List DownUpDescriptor := [⟨2048,32⟩, ⟨2049,32⟩, ⟨2050,32⟩, ⟨2051,32⟩]
theorem m05Block00_checked : checkPreparedRoutes base 5 entries m05Block00 = true := by decide +kernel
def m05 : List DownUpDescriptor := m05Block00
def m05_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (4, 6), (6, 7), (7, 8)]
theorem m05_twins_checked : m05_twins.all (fun p => decide (usefulTwinPair base 5 p)) = true := by decide +kernel
theorem m05_proposals : canonicalProposalBank base ups downs 5 m05_twins = m05 := by decide +kernel
theorem m05_covered : checkPreparedRoutes base 5 entries m05 = true :=
  m05Block00_checked

def m06Block00 : List DownUpDescriptor := [⟨2048,64⟩, ⟨2049,64⟩, ⟨2050,64⟩, ⟨2051,64⟩]
theorem m06Block00_checked : checkPreparedRoutes base 6 entries m06Block00 = true := by decide +kernel
def m06 : List DownUpDescriptor := m06Block00
def m06_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (4, 5), (5, 7), (7, 8)]
theorem m06_twins_checked : m06_twins.all (fun p => decide (usefulTwinPair base 6 p)) = true := by decide +kernel
theorem m06_proposals : canonicalProposalBank base ups downs 6 m06_twins = m06 := by decide +kernel
theorem m06_covered : checkPreparedRoutes base 6 entries m06 = true :=
  m06Block00_checked

def m07Block00 : List DownUpDescriptor := [⟨2048,128⟩, ⟨2049,128⟩, ⟨2050,128⟩, ⟨2051,128⟩]
theorem m07Block00_checked : checkPreparedRoutes base 7 entries m07Block00 = true := by decide +kernel
def m07 : List DownUpDescriptor := m07Block00
def m07_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (4, 5), (5, 6), (6, 8)]
theorem m07_twins_checked : m07_twins.all (fun p => decide (usefulTwinPair base 7 p)) = true := by decide +kernel
theorem m07_proposals : canonicalProposalBank base ups downs 7 m07_twins = m07 := by decide +kernel
theorem m07_covered : checkPreparedRoutes base 7 entries m07 = true :=
  m07Block00_checked

def m08Block00 : List DownUpDescriptor := [⟨2048,256⟩, ⟨2049,256⟩, ⟨2050,256⟩, ⟨2051,256⟩]
theorem m08Block00_checked : checkPreparedRoutes base 8 entries m08Block00 = true := by decide +kernel
def m08 : List DownUpDescriptor := m08Block00
def m08_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7)]
theorem m08_twins_checked : m08_twins.all (fun p => decide (usefulTwinPair base 8 p)) = true := by decide +kernel
theorem m08_proposals : canonicalProposalBank base ups downs 8 m08_twins = m08 := by decide +kernel
theorem m08_covered : checkPreparedRoutes base 8 entries m08 = true :=
  m08Block00_checked

def m09 : List DownUpDescriptor := []
def m09_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
theorem m09_twins_checked : m09_twins.all (fun p => decide (usefulTwinPair base 9 p)) = true := by decide +kernel
theorem m09_proposals : canonicalProposalBank base ups downs 9 m09_twins = m09 := by decide +kernel
theorem m09_covered : checkPreparedRoutes base 9 entries m09 = true :=
  rfl

def m10Block00 : List DownUpDescriptor := [⟨3073,0⟩, ⟨3073,4⟩, ⟨3073,12⟩, ⟨3073,28⟩, ⟨3073,60⟩, ⟨3073,124⟩, ⟨3073,252⟩, ⟨3073,508⟩, ⟨0,1532⟩, ⟨1,1532⟩, ⟨2048,1532⟩, ⟨2049,1532⟩]
theorem m10Block00_checked : checkPreparedRoutes base 10 entries m10Block00 = true := by decide +kernel
def m10 : List DownUpDescriptor := m10Block00
def m10_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
theorem m10_twins_checked : m10_twins.all (fun p => decide (usefulTwinPair base 10 p)) = true := by decide +kernel
theorem m10_proposals : canonicalProposalBank base ups downs 10 m10_twins = m10 := by decide +kernel
theorem m10_covered : checkPreparedRoutes base 10 entries m10 = true :=
  m10Block00_checked

def m11Block00 : List DownUpDescriptor := [⟨2048,0⟩, ⟨2048,4⟩, ⟨2048,12⟩, ⟨2048,28⟩, ⟨2048,60⟩, ⟨2048,124⟩, ⟨2048,252⟩, ⟨2048,508⟩, ⟨2048,1532⟩]
theorem m11Block00_checked : checkPreparedRoutes base 11 entries m11Block00 = true := by decide +kernel
def m11 : List DownUpDescriptor := m11Block00
def m11_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
theorem m11_twins_checked : m11_twins.all (fun p => decide (usefulTwinPair base 11 p)) = true := by decide +kernel
theorem m11_proposals : canonicalProposalBank base ups downs 11 m11_twins = m11 := by decide +kernel
theorem m11_covered : checkPreparedRoutes base 11 entries m11 = true :=
  m11Block00_checked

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

end C266

namespace C267

def base : Rows := [2044, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 508, 2045]
def entries : List RouteWitness := []
def ups : List (Fin 12 × Fin 12) := [(11, 0)]
def downs : List (Fin 12 × Fin 12) := [(0, 11), (10, 0)]
theorem ups_checked : upPairs base = ups := by decide +kernel
theorem downs_checked : downPairs base = downs := by decide +kernel
theorem verified : entries.all RouteWitness.verified = true := by decide +kernel
theorem resolved : entries.all (fun x => models.contains x.model) = true := by decide +kernel

def m00Block00 : List DownUpDescriptor := [⟨0,2045⟩, ⟨2048,2045⟩]
theorem m00Block00_checked : checkPreparedRoutes base 0 entries m00Block00 = true := by decide +kernel
def m00 : List DownUpDescriptor := m00Block00
def m00_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
theorem m00_twins_checked : m00_twins.all (fun p => decide (usefulTwinPair base 0 p)) = true := by decide +kernel
theorem m00_proposals : canonicalProposalBank base ups downs 0 m00_twins = m00 := by decide +kernel
theorem m00_covered : checkPreparedRoutes base 0 entries m00 = true :=
  m00Block00_checked

def m01 : List DownUpDescriptor := []
def m01_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
theorem m01_twins_checked : m01_twins.all (fun p => decide (usefulTwinPair base 1 p)) = true := by decide +kernel
theorem m01_proposals : canonicalProposalBank base ups downs 1 m01_twins = m01 := by decide +kernel
theorem m01_covered : checkPreparedRoutes base 1 entries m01 = true :=
  rfl

def m02 : List DownUpDescriptor := []
def m02_twins : List (Fin 12 × Fin 12) := [(3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
theorem m02_twins_checked : m02_twins.all (fun p => decide (usefulTwinPair base 2 p)) = true := by decide +kernel
theorem m02_proposals : canonicalProposalBank base ups downs 2 m02_twins = m02 := by decide +kernel
theorem m02_covered : checkPreparedRoutes base 2 entries m02 = true :=
  rfl

def m03 : List DownUpDescriptor := []
def m03_twins : List (Fin 12 × Fin 12) := [(2, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
theorem m03_twins_checked : m03_twins.all (fun p => decide (usefulTwinPair base 3 p)) = true := by decide +kernel
theorem m03_proposals : canonicalProposalBank base ups downs 3 m03_twins = m03 := by decide +kernel
theorem m03_covered : checkPreparedRoutes base 3 entries m03 = true :=
  rfl

def m04 : List DownUpDescriptor := []
def m04_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 5), (5, 6), (6, 7), (7, 8)]
theorem m04_twins_checked : m04_twins.all (fun p => decide (usefulTwinPair base 4 p)) = true := by decide +kernel
theorem m04_proposals : canonicalProposalBank base ups downs 4 m04_twins = m04 := by decide +kernel
theorem m04_covered : checkPreparedRoutes base 4 entries m04 = true :=
  rfl

def m05 : List DownUpDescriptor := []
def m05_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (4, 6), (6, 7), (7, 8)]
theorem m05_twins_checked : m05_twins.all (fun p => decide (usefulTwinPair base 5 p)) = true := by decide +kernel
theorem m05_proposals : canonicalProposalBank base ups downs 5 m05_twins = m05 := by decide +kernel
theorem m05_covered : checkPreparedRoutes base 5 entries m05 = true :=
  rfl

def m06 : List DownUpDescriptor := []
def m06_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (4, 5), (5, 7), (7, 8)]
theorem m06_twins_checked : m06_twins.all (fun p => decide (usefulTwinPair base 6 p)) = true := by decide +kernel
theorem m06_proposals : canonicalProposalBank base ups downs 6 m06_twins = m06 := by decide +kernel
theorem m06_covered : checkPreparedRoutes base 6 entries m06 = true :=
  rfl

def m07 : List DownUpDescriptor := []
def m07_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (4, 5), (5, 6), (6, 8)]
theorem m07_twins_checked : m07_twins.all (fun p => decide (usefulTwinPair base 7 p)) = true := by decide +kernel
theorem m07_proposals : canonicalProposalBank base ups downs 7 m07_twins = m07 := by decide +kernel
theorem m07_covered : checkPreparedRoutes base 7 entries m07 = true :=
  rfl

def m08 : List DownUpDescriptor := []
def m08_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7)]
theorem m08_twins_checked : m08_twins.all (fun p => decide (usefulTwinPair base 8 p)) = true := by decide +kernel
theorem m08_proposals : canonicalProposalBank base ups downs 8 m08_twins = m08 := by decide +kernel
theorem m08_covered : checkPreparedRoutes base 8 entries m08 = true :=
  rfl

def m09 : List DownUpDescriptor := []
def m09_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
theorem m09_twins_checked : m09_twins.all (fun p => decide (usefulTwinPair base 9 p)) = true := by decide +kernel
theorem m09_proposals : canonicalProposalBank base ups downs 9 m09_twins = m09 := by decide +kernel
theorem m09_covered : checkPreparedRoutes base 9 entries m09 = true :=
  rfl

def m10 : List DownUpDescriptor := []
def m10_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
theorem m10_twins_checked : m10_twins.all (fun p => decide (usefulTwinPair base 10 p)) = true := by decide +kernel
theorem m10_proposals : canonicalProposalBank base ups downs 10 m10_twins = m10 := by decide +kernel
theorem m10_covered : checkPreparedRoutes base 10 entries m10 = true :=
  rfl

def m11Block00 : List DownUpDescriptor := [⟨2048,1532⟩, ⟨2048,2044⟩]
theorem m11Block00_checked : checkPreparedRoutes base 11 entries m11Block00 = true := by decide +kernel
def m11 : List DownUpDescriptor := m11Block00
def m11_twins : List (Fin 12 × Fin 12) := [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
theorem m11_twins_checked : m11_twins.all (fun p => decide (usefulTwinPair base 11 p)) = true := by decide +kernel
theorem m11_proposals : canonicalProposalBank base ups downs 11 m11_twins = m11 := by decide +kernel
theorem m11_covered : checkPreparedRoutes base 11 entries m11 = true :=
  m11Block00_checked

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

end C267

end ThirteenTenCore.FinalRoutes.TwinPrepared
