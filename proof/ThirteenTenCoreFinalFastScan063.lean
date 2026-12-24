module

public import ThirteenTenCoreFinalSupport
public import ThirteenBeatAnchorPreparedRoutes
public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace ThirteenTenCore.FinalRoutes.Prepared

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace C126

def base : Rows := [2044, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 1052]
def entries : List RouteWitness := [⟨[2044, 5116, 0, 0, 0, 0, 0, 0, 0, 0, 28, 5148, 4],2,[6124, 5116, 0, 0, 4096, 0, 0, 0, 0, 0, 4108, 5148, 0],[0, 1, 12, 2, 3, 5, 6, 7, 8, 9, 10, 11, 4]⟩, ⟨[2044, 5116, 0, 0, 0, 0, 0, 0, 0, 0, 28, 5148, 8],3,[6124, 5116, 0, 0, 4096, 0, 0, 0, 0, 0, 4108, 5148, 0],[0, 1, 2, 12, 3, 5, 6, 7, 8, 9, 10, 11, 4]⟩, ⟨[2044, 5116, 0, 0, 0, 0, 0, 0, 0, 0, 28, 5148, 16],4,[6124, 5116, 0, 0, 4096, 0, 0, 0, 0, 0, 4108, 5148, 0],[0, 1, 2, 3, 12, 5, 6, 7, 8, 9, 10, 11, 4]⟩]
def ups : List (Fin 12 × Fin 12) := [(11, 10)]
def downs : List (Fin 12 × Fin 12) := []
theorem ups_checked : upPairs base = ups := by decide +kernel
theorem downs_checked : downPairs base = downs := by decide +kernel
theorem verified : entries.all RouteWitness.verified = true := by decide +kernel
theorem resolved : entries.all (fun x => models.contains x.model) = true := by decide +kernel

def m00 : List DownUpDescriptor := []
theorem m00_proposals : knownProposals base ups downs 0 = m00 := by decide +kernel
theorem m00_covered : checkPreparedRoutes base 0 entries m00 = true :=
  rfl

def m01 : List DownUpDescriptor := []
theorem m01_proposals : knownProposals base ups downs 1 = m01 := by decide +kernel
theorem m01_covered : checkPreparedRoutes base 1 entries m01 = true :=
  rfl

def m02Block00 : List DownUpDescriptor := [⟨2048,4⟩, ⟨2049,4⟩, ⟨2050,4⟩, ⟨2051,4⟩]
theorem m02Block00_checked : checkPreparedRoutes base 2 entries m02Block00 = true := by decide +kernel
def m02 : List DownUpDescriptor := m02Block00
theorem m02_proposals : knownProposals base ups downs 2 = m02 := by decide +kernel
theorem m02_covered : checkPreparedRoutes base 2 entries m02 = true :=
  m02Block00_checked

def m03Block00 : List DownUpDescriptor := [⟨2048,8⟩, ⟨2049,8⟩, ⟨2050,8⟩, ⟨2051,8⟩]
theorem m03Block00_checked : checkPreparedRoutes base 3 entries m03Block00 = true := by decide +kernel
def m03 : List DownUpDescriptor := m03Block00
theorem m03_proposals : knownProposals base ups downs 3 = m03 := by decide +kernel
theorem m03_covered : checkPreparedRoutes base 3 entries m03 = true :=
  m03Block00_checked

def m04Block00 : List DownUpDescriptor := [⟨2048,16⟩, ⟨2049,16⟩, ⟨2050,16⟩, ⟨2051,16⟩]
theorem m04Block00_checked : checkPreparedRoutes base 4 entries m04Block00 = true := by decide +kernel
def m04 : List DownUpDescriptor := m04Block00
theorem m04_proposals : knownProposals base ups downs 4 = m04 := by decide +kernel
theorem m04_covered : checkPreparedRoutes base 4 entries m04 = true :=
  m04Block00_checked

def m05 : List DownUpDescriptor := []
theorem m05_proposals : knownProposals base ups downs 5 = m05 := by decide +kernel
theorem m05_covered : checkPreparedRoutes base 5 entries m05 = true :=
  rfl

def m06 : List DownUpDescriptor := []
theorem m06_proposals : knownProposals base ups downs 6 = m06 := by decide +kernel
theorem m06_covered : checkPreparedRoutes base 6 entries m06 = true :=
  rfl

def m07 : List DownUpDescriptor := []
theorem m07_proposals : knownProposals base ups downs 7 = m07 := by decide +kernel
theorem m07_covered : checkPreparedRoutes base 7 entries m07 = true :=
  rfl

def m08 : List DownUpDescriptor := []
theorem m08_proposals : knownProposals base ups downs 8 = m08 := by decide +kernel
theorem m08_covered : checkPreparedRoutes base 8 entries m08 = true :=
  rfl

def m09 : List DownUpDescriptor := []
theorem m09_proposals : knownProposals base ups downs 9 = m09 := by decide +kernel
theorem m09_covered : checkPreparedRoutes base 9 entries m09 = true :=
  rfl

def m10Block00 : List DownUpDescriptor := [⟨3073,0⟩, ⟨3073,4⟩, ⟨3073,8⟩, ⟨3073,12⟩, ⟨3073,16⟩, ⟨3073,20⟩, ⟨3073,24⟩, ⟨3073,28⟩, ⟨0,1052⟩, ⟨1,1052⟩, ⟨2048,1052⟩, ⟨2049,1052⟩]
theorem m10Block00_checked : checkPreparedRoutes base 10 entries m10Block00 = true := by decide +kernel
def m10 : List DownUpDescriptor := m10Block00
theorem m10_proposals : knownProposals base ups downs 10 = m10 := by decide +kernel
theorem m10_covered : checkPreparedRoutes base 10 entries m10 = true :=
  m10Block00_checked

def m11Block00 : List DownUpDescriptor := [⟨2048,0⟩, ⟨2048,4⟩, ⟨2048,8⟩, ⟨2048,12⟩, ⟨2048,16⟩, ⟨2048,20⟩, ⟨2048,24⟩, ⟨2048,28⟩, ⟨2048,1052⟩]
theorem m11Block00_checked : checkPreparedRoutes base 11 entries m11Block00 = true := by decide +kernel
def m11 : List DownUpDescriptor := m11Block00
theorem m11_proposals : knownProposals base ups downs 11 = m11 := by decide +kernel
theorem m11_covered : checkPreparedRoutes base 11 entries m11 = true :=
  m11Block00_checked

theorem exact_scan {mark : Fin 12} {raw : Rows}
    (found : raw ∈ prunedMarkedRows base mark) : Disposition mark raw := by
  apply outcome verified resolved
  fin_cases mark
  · exact checked_prepared_routes_sound ups_checked downs_checked m00_proposals m00_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m01_proposals m01_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m02_proposals m02_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m03_proposals m03_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m04_proposals m04_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m05_proposals m05_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m06_proposals m06_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m07_proposals m07_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m08_proposals m08_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m09_proposals m09_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m10_proposals m10_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m11_proposals m11_covered found

#print axioms exact_scan

end C126

namespace C127

def base : Rows := [2044, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 2045]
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
theorem m00_proposals : knownProposals base ups downs 0 = m00 := by decide +kernel
theorem m00_covered : checkPreparedRoutes base 0 entries m00 = true :=
  m00Block00_checked

def m01 : List DownUpDescriptor := []
theorem m01_proposals : knownProposals base ups downs 1 = m01 := by decide +kernel
theorem m01_covered : checkPreparedRoutes base 1 entries m01 = true :=
  rfl

def m02 : List DownUpDescriptor := []
theorem m02_proposals : knownProposals base ups downs 2 = m02 := by decide +kernel
theorem m02_covered : checkPreparedRoutes base 2 entries m02 = true :=
  rfl

def m03 : List DownUpDescriptor := []
theorem m03_proposals : knownProposals base ups downs 3 = m03 := by decide +kernel
theorem m03_covered : checkPreparedRoutes base 3 entries m03 = true :=
  rfl

def m04 : List DownUpDescriptor := []
theorem m04_proposals : knownProposals base ups downs 4 = m04 := by decide +kernel
theorem m04_covered : checkPreparedRoutes base 4 entries m04 = true :=
  rfl

def m05 : List DownUpDescriptor := []
theorem m05_proposals : knownProposals base ups downs 5 = m05 := by decide +kernel
theorem m05_covered : checkPreparedRoutes base 5 entries m05 = true :=
  rfl

def m06 : List DownUpDescriptor := []
theorem m06_proposals : knownProposals base ups downs 6 = m06 := by decide +kernel
theorem m06_covered : checkPreparedRoutes base 6 entries m06 = true :=
  rfl

def m07 : List DownUpDescriptor := []
theorem m07_proposals : knownProposals base ups downs 7 = m07 := by decide +kernel
theorem m07_covered : checkPreparedRoutes base 7 entries m07 = true :=
  rfl

def m08 : List DownUpDescriptor := []
theorem m08_proposals : knownProposals base ups downs 8 = m08 := by decide +kernel
theorem m08_covered : checkPreparedRoutes base 8 entries m08 = true :=
  rfl

def m09 : List DownUpDescriptor := []
theorem m09_proposals : knownProposals base ups downs 9 = m09 := by decide +kernel
theorem m09_covered : checkPreparedRoutes base 9 entries m09 = true :=
  rfl

def m10 : List DownUpDescriptor := []
theorem m10_proposals : knownProposals base ups downs 10 = m10 := by decide +kernel
theorem m10_covered : checkPreparedRoutes base 10 entries m10 = true :=
  rfl

def m11Block00 : List DownUpDescriptor := [⟨2048,1052⟩, ⟨2048,1084⟩, ⟨2048,1116⟩, ⟨2048,1148⟩, ⟨2048,1180⟩, ⟨2048,1212⟩, ⟨2048,1244⟩, ⟨2048,1276⟩, ⟨2048,1308⟩, ⟨2048,1340⟩, ⟨2048,1372⟩, ⟨2048,1404⟩, ⟨2048,1436⟩, ⟨2048,1468⟩, ⟨2048,1500⟩, ⟨2048,1532⟩, ⟨2048,1564⟩, ⟨2048,1596⟩, ⟨2048,1628⟩, ⟨2048,1660⟩, ⟨2048,1692⟩, ⟨2048,1724⟩, ⟨2048,1756⟩, ⟨2048,1788⟩]
theorem m11Block00_checked : checkPreparedRoutes base 11 entries m11Block00 = true := by decide +kernel
def m11Block01 : List DownUpDescriptor := [⟨2048,1820⟩, ⟨2048,1852⟩, ⟨2048,1884⟩, ⟨2048,1916⟩, ⟨2048,1948⟩, ⟨2048,1980⟩, ⟨2048,2012⟩, ⟨2048,2044⟩]
theorem m11Block01_checked : checkPreparedRoutes base 11 entries m11Block01 = true := by decide +kernel
def m11 : List DownUpDescriptor := m11Block00 ++ m11Block01
theorem m11_proposals : knownProposals base ups downs 11 = m11 := by decide +kernel
theorem m11_covered : checkPreparedRoutes base 11 entries m11 = true :=
  by simp only [m11,checkPreparedRoutes_append,m11Block00_checked,m11Block01_checked,Bool.and_self]

theorem exact_scan {mark : Fin 12} {raw : Rows}
    (found : raw ∈ prunedMarkedRows base mark) : Disposition mark raw := by
  apply outcome verified resolved
  fin_cases mark
  · exact checked_prepared_routes_sound ups_checked downs_checked m00_proposals m00_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m01_proposals m01_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m02_proposals m02_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m03_proposals m03_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m04_proposals m04_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m05_proposals m05_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m06_proposals m06_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m07_proposals m07_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m08_proposals m08_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m09_proposals m09_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m10_proposals m10_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m11_proposals m11_covered found

#print axioms exact_scan

end C127

end ThirteenTenCore.FinalRoutes.Prepared
