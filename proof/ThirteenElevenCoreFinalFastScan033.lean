module

public import ThirteenElevenCoreFinalSupport
public import ThirteenBeatAnchorPreparedRoutes
public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace ThirteenElevenCore.FinalRoutes.Prepared

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace C066

def base : Rows := [2040, 2040, 120, 0, 0, 0, 0, 0, 0, 0, 0, 128]
def entries : List RouteWitness := []
def ups : List (Fin 12 × Fin 12) := [(11, 7)]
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

def m07Block00 : List DownUpDescriptor := [⟨2179,0⟩, ⟨0,128⟩, ⟨1,128⟩, ⟨2,128⟩, ⟨3,128⟩, ⟨2048,128⟩, ⟨2049,128⟩, ⟨2050,128⟩, ⟨2051,128⟩]
theorem m07Block00_checked : checkPreparedRoutes base 7 entries m07Block00 = true := by decide +kernel
def m07 : List DownUpDescriptor := m07Block00
theorem m07_proposals : knownProposals base ups downs 7 = m07 := by decide +kernel
theorem m07_covered : checkPreparedRoutes base 7 entries m07 = true :=
  m07Block00_checked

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

def m11Block00 : List DownUpDescriptor := [⟨2048,0⟩, ⟨2048,128⟩]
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

end C066

namespace C067

def base : Rows := [2040, 2040, 120, 0, 0, 0, 0, 0, 0, 0, 0, 2041]
def entries : List RouteWitness := []
def ups : List (Fin 12 × Fin 12) := [(11, 0)]
def downs : List (Fin 12 × Fin 12) := [(0, 11)]
theorem ups_checked : upPairs base = ups := by decide +kernel
theorem downs_checked : downPairs base = downs := by decide +kernel
theorem verified : entries.all RouteWitness.verified = true := by decide +kernel
theorem resolved : entries.all (fun x => models.contains x.model) = true := by decide +kernel

def m00Block00 : List DownUpDescriptor := [⟨0,2041⟩, ⟨2048,2041⟩]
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

def m11Block00 : List DownUpDescriptor := [⟨2048,0⟩, ⟨2048,8⟩, ⟨2048,16⟩, ⟨2048,24⟩, ⟨2048,32⟩, ⟨2048,40⟩, ⟨2048,48⟩, ⟨2048,56⟩, ⟨2048,64⟩, ⟨2048,72⟩, ⟨2048,80⟩, ⟨2048,88⟩, ⟨2048,96⟩, ⟨2048,104⟩, ⟨2048,112⟩, ⟨2048,120⟩, ⟨2048,128⟩, ⟨2048,136⟩, ⟨2048,144⟩, ⟨2048,152⟩, ⟨2048,160⟩, ⟨2048,168⟩, ⟨2048,176⟩, ⟨2048,184⟩]
theorem m11Block00_checked : checkPreparedRoutes base 11 entries m11Block00 = true := by decide +kernel
def m11Block01 : List DownUpDescriptor := [⟨2048,192⟩, ⟨2048,200⟩, ⟨2048,208⟩, ⟨2048,216⟩, ⟨2048,224⟩, ⟨2048,232⟩, ⟨2048,240⟩, ⟨2048,248⟩, ⟨2048,256⟩, ⟨2048,264⟩, ⟨2048,272⟩, ⟨2048,280⟩, ⟨2048,288⟩, ⟨2048,296⟩, ⟨2048,304⟩, ⟨2048,312⟩, ⟨2048,320⟩, ⟨2048,328⟩, ⟨2048,336⟩, ⟨2048,344⟩, ⟨2048,352⟩, ⟨2048,360⟩, ⟨2048,368⟩, ⟨2048,376⟩]
theorem m11Block01_checked : checkPreparedRoutes base 11 entries m11Block01 = true := by decide +kernel
def m11Block02 : List DownUpDescriptor := [⟨2048,384⟩, ⟨2048,392⟩, ⟨2048,400⟩, ⟨2048,408⟩, ⟨2048,416⟩, ⟨2048,424⟩, ⟨2048,432⟩, ⟨2048,440⟩, ⟨2048,448⟩, ⟨2048,456⟩, ⟨2048,464⟩, ⟨2048,472⟩, ⟨2048,480⟩, ⟨2048,488⟩, ⟨2048,496⟩, ⟨2048,504⟩, ⟨2048,512⟩, ⟨2048,520⟩, ⟨2048,528⟩, ⟨2048,536⟩, ⟨2048,544⟩, ⟨2048,552⟩, ⟨2048,560⟩, ⟨2048,568⟩]
theorem m11Block02_checked : checkPreparedRoutes base 11 entries m11Block02 = true := by decide +kernel
def m11Block03 : List DownUpDescriptor := [⟨2048,576⟩, ⟨2048,584⟩, ⟨2048,592⟩, ⟨2048,600⟩, ⟨2048,608⟩, ⟨2048,616⟩, ⟨2048,624⟩, ⟨2048,632⟩, ⟨2048,640⟩, ⟨2048,648⟩, ⟨2048,656⟩, ⟨2048,664⟩, ⟨2048,672⟩, ⟨2048,680⟩, ⟨2048,688⟩, ⟨2048,696⟩, ⟨2048,704⟩, ⟨2048,712⟩, ⟨2048,720⟩, ⟨2048,728⟩, ⟨2048,736⟩, ⟨2048,744⟩, ⟨2048,752⟩, ⟨2048,760⟩]
theorem m11Block03_checked : checkPreparedRoutes base 11 entries m11Block03 = true := by decide +kernel
def m11Block04 : List DownUpDescriptor := [⟨2048,768⟩, ⟨2048,776⟩, ⟨2048,784⟩, ⟨2048,792⟩, ⟨2048,800⟩, ⟨2048,808⟩, ⟨2048,816⟩, ⟨2048,824⟩, ⟨2048,832⟩, ⟨2048,840⟩, ⟨2048,848⟩, ⟨2048,856⟩, ⟨2048,864⟩, ⟨2048,872⟩, ⟨2048,880⟩, ⟨2048,888⟩, ⟨2048,896⟩, ⟨2048,904⟩, ⟨2048,912⟩, ⟨2048,920⟩, ⟨2048,928⟩, ⟨2048,936⟩, ⟨2048,944⟩, ⟨2048,952⟩]
theorem m11Block04_checked : checkPreparedRoutes base 11 entries m11Block04 = true := by decide +kernel
def m11Block05 : List DownUpDescriptor := [⟨2048,960⟩, ⟨2048,968⟩, ⟨2048,976⟩, ⟨2048,984⟩, ⟨2048,992⟩, ⟨2048,1000⟩, ⟨2048,1008⟩, ⟨2048,1016⟩, ⟨2048,1024⟩, ⟨2048,1032⟩, ⟨2048,1040⟩, ⟨2048,1048⟩, ⟨2048,1056⟩, ⟨2048,1064⟩, ⟨2048,1072⟩, ⟨2048,1080⟩, ⟨2048,1088⟩, ⟨2048,1096⟩, ⟨2048,1104⟩, ⟨2048,1112⟩, ⟨2048,1120⟩, ⟨2048,1128⟩, ⟨2048,1136⟩, ⟨2048,1144⟩]
theorem m11Block05_checked : checkPreparedRoutes base 11 entries m11Block05 = true := by decide +kernel
def m11Block06 : List DownUpDescriptor := [⟨2048,1152⟩, ⟨2048,1160⟩, ⟨2048,1168⟩, ⟨2048,1176⟩, ⟨2048,1184⟩, ⟨2048,1192⟩, ⟨2048,1200⟩, ⟨2048,1208⟩, ⟨2048,1216⟩, ⟨2048,1224⟩, ⟨2048,1232⟩, ⟨2048,1240⟩, ⟨2048,1248⟩, ⟨2048,1256⟩, ⟨2048,1264⟩, ⟨2048,1272⟩, ⟨2048,1280⟩, ⟨2048,1288⟩, ⟨2048,1296⟩, ⟨2048,1304⟩, ⟨2048,1312⟩, ⟨2048,1320⟩, ⟨2048,1328⟩, ⟨2048,1336⟩]
theorem m11Block06_checked : checkPreparedRoutes base 11 entries m11Block06 = true := by decide +kernel
def m11Block07 : List DownUpDescriptor := [⟨2048,1344⟩, ⟨2048,1352⟩, ⟨2048,1360⟩, ⟨2048,1368⟩, ⟨2048,1376⟩, ⟨2048,1384⟩, ⟨2048,1392⟩, ⟨2048,1400⟩, ⟨2048,1408⟩, ⟨2048,1416⟩, ⟨2048,1424⟩, ⟨2048,1432⟩, ⟨2048,1440⟩, ⟨2048,1448⟩, ⟨2048,1456⟩, ⟨2048,1464⟩, ⟨2048,1472⟩, ⟨2048,1480⟩, ⟨2048,1488⟩, ⟨2048,1496⟩, ⟨2048,1504⟩, ⟨2048,1512⟩, ⟨2048,1520⟩, ⟨2048,1528⟩]
theorem m11Block07_checked : checkPreparedRoutes base 11 entries m11Block07 = true := by decide +kernel
def m11Block08 : List DownUpDescriptor := [⟨2048,1536⟩, ⟨2048,1544⟩, ⟨2048,1552⟩, ⟨2048,1560⟩, ⟨2048,1568⟩, ⟨2048,1576⟩, ⟨2048,1584⟩, ⟨2048,1592⟩, ⟨2048,1600⟩, ⟨2048,1608⟩, ⟨2048,1616⟩, ⟨2048,1624⟩, ⟨2048,1632⟩, ⟨2048,1640⟩, ⟨2048,1648⟩, ⟨2048,1656⟩, ⟨2048,1664⟩, ⟨2048,1672⟩, ⟨2048,1680⟩, ⟨2048,1688⟩, ⟨2048,1696⟩, ⟨2048,1704⟩, ⟨2048,1712⟩, ⟨2048,1720⟩]
theorem m11Block08_checked : checkPreparedRoutes base 11 entries m11Block08 = true := by decide +kernel
def m11Block09 : List DownUpDescriptor := [⟨2048,1728⟩, ⟨2048,1736⟩, ⟨2048,1744⟩, ⟨2048,1752⟩, ⟨2048,1760⟩, ⟨2048,1768⟩, ⟨2048,1776⟩, ⟨2048,1784⟩, ⟨2048,1792⟩, ⟨2048,1800⟩, ⟨2048,1808⟩, ⟨2048,1816⟩, ⟨2048,1824⟩, ⟨2048,1832⟩, ⟨2048,1840⟩, ⟨2048,1848⟩, ⟨2048,1856⟩, ⟨2048,1864⟩, ⟨2048,1872⟩, ⟨2048,1880⟩, ⟨2048,1888⟩, ⟨2048,1896⟩, ⟨2048,1904⟩, ⟨2048,1912⟩]
theorem m11Block09_checked : checkPreparedRoutes base 11 entries m11Block09 = true := by decide +kernel
def m11Block10 : List DownUpDescriptor := [⟨2048,1920⟩, ⟨2048,1928⟩, ⟨2048,1936⟩, ⟨2048,1944⟩, ⟨2048,1952⟩, ⟨2048,1960⟩, ⟨2048,1968⟩, ⟨2048,1976⟩, ⟨2048,1984⟩, ⟨2048,1992⟩, ⟨2048,2000⟩, ⟨2048,2008⟩, ⟨2048,2016⟩, ⟨2048,2024⟩, ⟨2048,2032⟩, ⟨2048,2040⟩, ⟨2048,2041⟩]
theorem m11Block10_checked : checkPreparedRoutes base 11 entries m11Block10 = true := by decide +kernel
def m11 : List DownUpDescriptor := m11Block00 ++ m11Block01 ++ m11Block02 ++ m11Block03 ++ m11Block04 ++ m11Block05 ++ m11Block06 ++ m11Block07 ++ m11Block08 ++ m11Block09 ++ m11Block10
theorem m11_proposals : knownProposals base ups downs 11 = m11 := by decide +kernel
theorem m11_covered : checkPreparedRoutes base 11 entries m11 = true :=
  by simp only [m11,checkPreparedRoutes_append,m11Block00_checked,m11Block01_checked,m11Block02_checked,m11Block03_checked,m11Block04_checked,m11Block05_checked,m11Block06_checked,m11Block07_checked,m11Block08_checked,m11Block09_checked,m11Block10_checked,Bool.and_self]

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

end C067

end ThirteenElevenCore.FinalRoutes.Prepared
