module

public import ThirteenTenCoreFinalSupport
public import ThirteenBeatAnchorPreparedRoutes
public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace ThirteenTenCore.FinalRoutes.Prepared

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace C118

def base : Rows := [4092, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1276]
def entries : List RouteWitness := [⟨[8188, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1276, 1804],0,[1804, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1276, 4093],[12, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩]
def ups : List (Fin 12 × Fin 12) := []
def downs : List (Fin 12 × Fin 12) := [(10, 11), (11, 0)]
theorem ups_checked : upPairs base = ups := by decide +kernel
theorem downs_checked : downPairs base = downs := by decide +kernel
theorem verified : entries.all RouteWitness.verified = true := by decide +kernel
theorem resolved : entries.all (fun x => models.contains x.model) = true := by decide +kernel

def m00Block00 : List DownUpDescriptor := [⟨1,1036⟩, ⟨1,1052⟩, ⟨1,1068⟩, ⟨1,1084⟩, ⟨1,1100⟩, ⟨1,1116⟩, ⟨1,1132⟩, ⟨1,1148⟩, ⟨1,1164⟩, ⟨1,1180⟩, ⟨1,1196⟩, ⟨1,1212⟩, ⟨1,1228⟩, ⟨1,1244⟩, ⟨1,1260⟩, ⟨1,1276⟩, ⟨1,1292⟩, ⟨1,1308⟩, ⟨1,1324⟩, ⟨1,1340⟩, ⟨1,1356⟩, ⟨1,1372⟩, ⟨1,1388⟩, ⟨1,1404⟩]
theorem m00Block00_checked : checkPreparedRoutes base 0 entries m00Block00 = true := by decide +kernel
def m00Block01 : List DownUpDescriptor := [⟨1,1420⟩, ⟨1,1436⟩, ⟨1,1452⟩, ⟨1,1468⟩, ⟨1,1484⟩, ⟨1,1500⟩, ⟨1,1516⟩, ⟨1,1532⟩, ⟨1,1548⟩, ⟨1,1564⟩, ⟨1,1580⟩, ⟨1,1596⟩, ⟨1,1612⟩, ⟨1,1628⟩, ⟨1,1644⟩, ⟨1,1660⟩, ⟨1,1676⟩, ⟨1,1692⟩, ⟨1,1708⟩, ⟨1,1724⟩, ⟨1,1740⟩, ⟨1,1756⟩, ⟨1,1772⟩, ⟨1,1788⟩]
theorem m00Block01_checked : checkPreparedRoutes base 0 entries m00Block01 = true := by decide +kernel
def m00Block02 : List DownUpDescriptor := [⟨1,1804⟩, ⟨1,1820⟩, ⟨1,1836⟩, ⟨1,1852⟩, ⟨1,1868⟩, ⟨1,1884⟩, ⟨1,1900⟩, ⟨1,1916⟩, ⟨1,1932⟩, ⟨1,1948⟩, ⟨1,1964⟩, ⟨1,1980⟩, ⟨1,1996⟩, ⟨1,2012⟩, ⟨1,2028⟩, ⟨1,2044⟩]
theorem m00Block02_checked : checkPreparedRoutes base 0 entries m00Block02 = true := by decide +kernel
def m00 : List DownUpDescriptor := m00Block00 ++ m00Block01 ++ m00Block02
theorem m00_proposals : knownProposals base ups downs 0 = m00 := by decide +kernel
theorem m00_covered : checkPreparedRoutes base 0 entries m00 = true :=
  by simp only [m00,checkPreparedRoutes_append,m00Block00_checked,m00Block01_checked,m00Block02_checked,Bool.and_self]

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

def m11Block00 : List DownUpDescriptor := [⟨0,3324⟩, ⟨1,3324⟩]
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

end C118

namespace C119

def base : Rows := [4092, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1532]
def entries : List RouteWitness := [⟨[8188, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1532, 1548],0,[1052, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 2028, 4093],[12, 1, 2, 3, 5, 6, 7, 8, 9, 4, 10, 11, 0]⟩]
def ups : List (Fin 12 × Fin 12) := []
def downs : List (Fin 12 × Fin 12) := [(10, 11), (11, 0)]
theorem ups_checked : upPairs base = ups := by decide +kernel
theorem downs_checked : downPairs base = downs := by decide +kernel
theorem verified : entries.all RouteWitness.verified = true := by decide +kernel
theorem resolved : entries.all (fun x => models.contains x.model) = true := by decide +kernel

def m00Block00 : List DownUpDescriptor := [⟨1,1036⟩, ⟨1,1052⟩, ⟨1,1068⟩, ⟨1,1084⟩, ⟨1,1100⟩, ⟨1,1116⟩, ⟨1,1132⟩, ⟨1,1148⟩, ⟨1,1164⟩, ⟨1,1180⟩, ⟨1,1196⟩, ⟨1,1212⟩, ⟨1,1228⟩, ⟨1,1244⟩, ⟨1,1260⟩, ⟨1,1276⟩, ⟨1,1292⟩, ⟨1,1308⟩, ⟨1,1324⟩, ⟨1,1340⟩, ⟨1,1356⟩, ⟨1,1372⟩, ⟨1,1388⟩, ⟨1,1404⟩]
theorem m00Block00_checked : checkPreparedRoutes base 0 entries m00Block00 = true := by decide +kernel
def m00Block01 : List DownUpDescriptor := [⟨1,1420⟩, ⟨1,1436⟩, ⟨1,1452⟩, ⟨1,1468⟩, ⟨1,1484⟩, ⟨1,1500⟩, ⟨1,1516⟩, ⟨1,1532⟩, ⟨1,1548⟩, ⟨1,1564⟩, ⟨1,1580⟩, ⟨1,1596⟩, ⟨1,1612⟩, ⟨1,1628⟩, ⟨1,1644⟩, ⟨1,1660⟩, ⟨1,1676⟩, ⟨1,1692⟩, ⟨1,1708⟩, ⟨1,1724⟩, ⟨1,1740⟩, ⟨1,1756⟩, ⟨1,1772⟩, ⟨1,1788⟩]
theorem m00Block01_checked : checkPreparedRoutes base 0 entries m00Block01 = true := by decide +kernel
def m00Block02 : List DownUpDescriptor := [⟨1,1804⟩, ⟨1,1820⟩, ⟨1,1836⟩, ⟨1,1852⟩, ⟨1,1868⟩, ⟨1,1884⟩, ⟨1,1900⟩, ⟨1,1916⟩, ⟨1,1932⟩, ⟨1,1948⟩, ⟨1,1964⟩, ⟨1,1980⟩, ⟨1,1996⟩, ⟨1,2012⟩, ⟨1,2028⟩, ⟨1,2044⟩]
theorem m00Block02_checked : checkPreparedRoutes base 0 entries m00Block02 = true := by decide +kernel
def m00 : List DownUpDescriptor := m00Block00 ++ m00Block01 ++ m00Block02
theorem m00_proposals : knownProposals base ups downs 0 = m00 := by decide +kernel
theorem m00_covered : checkPreparedRoutes base 0 entries m00 = true :=
  by simp only [m00,checkPreparedRoutes_append,m00Block00_checked,m00Block01_checked,m00Block02_checked,Bool.and_self]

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

def m11Block00 : List DownUpDescriptor := [⟨0,3580⟩, ⟨1,3580⟩]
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

end C119

end ThirteenTenCore.FinalRoutes.Prepared
