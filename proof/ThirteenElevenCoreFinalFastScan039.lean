module

public import ThirteenElevenCoreFinalSupport
public import ThirteenBeatAnchorPreparedRoutes
public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace ThirteenElevenCore.FinalRoutes.Prepared

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace C078

def base : Rows := [2040, 4088, 120, 0, 0, 0, 0, 0, 0, 0, 0, 136]
def entries : List RouteWitness := [⟨[2040, 8184, 120, 0, 0, 0, 0, 0, 0, 0, 0, 136, 2032],1,[136, 2040, 120, 0, 0, 0, 0, 0, 0, 0, 0, 2032, 4089],[1, 12, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 11]⟩, ⟨[2040, 8184, 120, 0, 0, 0, 0, 0, 0, 0, 0, 136, 1912],1,[136, 2040, 120, 0, 0, 0, 0, 0, 0, 0, 0, 1912, 4089],[1, 12, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 11]⟩]
def ups : List (Fin 12 × Fin 12) := []
def downs : List (Fin 12 × Fin 12) := [(11, 1)]
theorem ups_checked : upPairs base = ups := by decide +kernel
theorem downs_checked : downPairs base = downs := by decide +kernel
theorem verified : entries.all RouteWitness.verified = true := by decide +kernel
theorem resolved : entries.all (fun x => models.contains x.model) = true := by decide +kernel

def m00 : List DownUpDescriptor := []
theorem m00_proposals : knownProposals base ups downs 0 = m00 := by decide +kernel
theorem m00_covered : checkPreparedRoutes base 0 entries m00 = true :=
  rfl

def m01Block00 : List DownUpDescriptor := [⟨2,0⟩, ⟨2,8⟩, ⟨2,16⟩, ⟨2,24⟩, ⟨2,32⟩, ⟨2,40⟩, ⟨2,48⟩, ⟨2,56⟩, ⟨2,64⟩, ⟨2,72⟩, ⟨2,80⟩, ⟨2,88⟩, ⟨2,96⟩, ⟨2,104⟩, ⟨2,112⟩, ⟨2,120⟩, ⟨2,128⟩, ⟨2,136⟩, ⟨2,144⟩, ⟨2,152⟩, ⟨2,160⟩, ⟨2,168⟩, ⟨2,176⟩, ⟨2,184⟩]
theorem m01Block00_checked : checkPreparedRoutes base 1 entries m01Block00 = true := by decide +kernel
def m01Block01 : List DownUpDescriptor := [⟨2,192⟩, ⟨2,200⟩, ⟨2,208⟩, ⟨2,216⟩, ⟨2,224⟩, ⟨2,232⟩, ⟨2,240⟩, ⟨2,248⟩, ⟨2,256⟩, ⟨2,264⟩, ⟨2,272⟩, ⟨2,280⟩, ⟨2,288⟩, ⟨2,296⟩, ⟨2,304⟩, ⟨2,312⟩, ⟨2,320⟩, ⟨2,328⟩, ⟨2,336⟩, ⟨2,344⟩, ⟨2,352⟩, ⟨2,360⟩, ⟨2,368⟩, ⟨2,376⟩]
theorem m01Block01_checked : checkPreparedRoutes base 1 entries m01Block01 = true := by decide +kernel
def m01Block02 : List DownUpDescriptor := [⟨2,384⟩, ⟨2,392⟩, ⟨2,400⟩, ⟨2,408⟩, ⟨2,416⟩, ⟨2,424⟩, ⟨2,432⟩, ⟨2,440⟩, ⟨2,448⟩, ⟨2,456⟩, ⟨2,464⟩, ⟨2,472⟩, ⟨2,480⟩, ⟨2,488⟩, ⟨2,496⟩, ⟨2,504⟩, ⟨2,512⟩, ⟨2,520⟩, ⟨2,528⟩, ⟨2,536⟩, ⟨2,544⟩, ⟨2,552⟩, ⟨2,560⟩, ⟨2,568⟩]
theorem m01Block02_checked : checkPreparedRoutes base 1 entries m01Block02 = true := by decide +kernel
def m01Block03 : List DownUpDescriptor := [⟨2,576⟩, ⟨2,584⟩, ⟨2,592⟩, ⟨2,600⟩, ⟨2,608⟩, ⟨2,616⟩, ⟨2,624⟩, ⟨2,632⟩, ⟨2,640⟩, ⟨2,648⟩, ⟨2,656⟩, ⟨2,664⟩, ⟨2,672⟩, ⟨2,680⟩, ⟨2,688⟩, ⟨2,696⟩, ⟨2,704⟩, ⟨2,712⟩, ⟨2,720⟩, ⟨2,728⟩, ⟨2,736⟩, ⟨2,744⟩, ⟨2,752⟩, ⟨2,760⟩]
theorem m01Block03_checked : checkPreparedRoutes base 1 entries m01Block03 = true := by decide +kernel
def m01Block04 : List DownUpDescriptor := [⟨2,768⟩, ⟨2,776⟩, ⟨2,784⟩, ⟨2,792⟩, ⟨2,800⟩, ⟨2,808⟩, ⟨2,816⟩, ⟨2,824⟩, ⟨2,832⟩, ⟨2,840⟩, ⟨2,848⟩, ⟨2,856⟩, ⟨2,864⟩, ⟨2,872⟩, ⟨2,880⟩, ⟨2,888⟩, ⟨2,896⟩, ⟨2,904⟩, ⟨2,912⟩, ⟨2,920⟩, ⟨2,928⟩, ⟨2,936⟩, ⟨2,944⟩, ⟨2,952⟩]
theorem m01Block04_checked : checkPreparedRoutes base 1 entries m01Block04 = true := by decide +kernel
def m01Block05 : List DownUpDescriptor := [⟨2,960⟩, ⟨2,968⟩, ⟨2,976⟩, ⟨2,984⟩, ⟨2,992⟩, ⟨2,1000⟩, ⟨2,1008⟩, ⟨2,1016⟩, ⟨2,1024⟩, ⟨2,1032⟩, ⟨2,1040⟩, ⟨2,1048⟩, ⟨2,1056⟩, ⟨2,1064⟩, ⟨2,1072⟩, ⟨2,1080⟩, ⟨2,1088⟩, ⟨2,1096⟩, ⟨2,1104⟩, ⟨2,1112⟩, ⟨2,1120⟩, ⟨2,1128⟩, ⟨2,1136⟩, ⟨2,1144⟩]
theorem m01Block05_checked : checkPreparedRoutes base 1 entries m01Block05 = true := by decide +kernel
def m01Block06 : List DownUpDescriptor := [⟨2,1152⟩, ⟨2,1160⟩, ⟨2,1168⟩, ⟨2,1176⟩, ⟨2,1184⟩, ⟨2,1192⟩, ⟨2,1200⟩, ⟨2,1208⟩, ⟨2,1216⟩, ⟨2,1224⟩, ⟨2,1232⟩, ⟨2,1240⟩, ⟨2,1248⟩, ⟨2,1256⟩, ⟨2,1264⟩, ⟨2,1272⟩, ⟨2,1280⟩, ⟨2,1288⟩, ⟨2,1296⟩, ⟨2,1304⟩, ⟨2,1312⟩, ⟨2,1320⟩, ⟨2,1328⟩, ⟨2,1336⟩]
theorem m01Block06_checked : checkPreparedRoutes base 1 entries m01Block06 = true := by decide +kernel
def m01Block07 : List DownUpDescriptor := [⟨2,1344⟩, ⟨2,1352⟩, ⟨2,1360⟩, ⟨2,1368⟩, ⟨2,1376⟩, ⟨2,1384⟩, ⟨2,1392⟩, ⟨2,1400⟩, ⟨2,1408⟩, ⟨2,1416⟩, ⟨2,1424⟩, ⟨2,1432⟩, ⟨2,1440⟩, ⟨2,1448⟩, ⟨2,1456⟩, ⟨2,1464⟩, ⟨2,1472⟩, ⟨2,1480⟩, ⟨2,1488⟩, ⟨2,1496⟩, ⟨2,1504⟩, ⟨2,1512⟩, ⟨2,1520⟩, ⟨2,1528⟩]
theorem m01Block07_checked : checkPreparedRoutes base 1 entries m01Block07 = true := by decide +kernel
def m01Block08 : List DownUpDescriptor := [⟨2,1536⟩, ⟨2,1544⟩, ⟨2,1552⟩, ⟨2,1560⟩, ⟨2,1568⟩, ⟨2,1576⟩, ⟨2,1584⟩, ⟨2,1592⟩, ⟨2,1600⟩, ⟨2,1608⟩, ⟨2,1616⟩, ⟨2,1624⟩, ⟨2,1632⟩, ⟨2,1640⟩, ⟨2,1648⟩, ⟨2,1656⟩, ⟨2,1664⟩, ⟨2,1672⟩, ⟨2,1680⟩, ⟨2,1688⟩, ⟨2,1696⟩, ⟨2,1704⟩, ⟨2,1712⟩, ⟨2,1720⟩]
theorem m01Block08_checked : checkPreparedRoutes base 1 entries m01Block08 = true := by decide +kernel
def m01Block09 : List DownUpDescriptor := [⟨2,1728⟩, ⟨2,1736⟩, ⟨2,1744⟩, ⟨2,1752⟩, ⟨2,1760⟩, ⟨2,1768⟩, ⟨2,1776⟩, ⟨2,1784⟩, ⟨2,1792⟩, ⟨2,1800⟩, ⟨2,1808⟩, ⟨2,1816⟩, ⟨2,1824⟩, ⟨2,1832⟩, ⟨2,1840⟩, ⟨2,1848⟩, ⟨2,1856⟩, ⟨2,1864⟩, ⟨2,1872⟩, ⟨2,1880⟩, ⟨2,1888⟩, ⟨2,1896⟩, ⟨2,1904⟩, ⟨2,1912⟩]
theorem m01Block09_checked : checkPreparedRoutes base 1 entries m01Block09 = true := by decide +kernel
def m01Block10 : List DownUpDescriptor := [⟨2,1920⟩, ⟨2,1928⟩, ⟨2,1936⟩, ⟨2,1944⟩, ⟨2,1952⟩, ⟨2,1960⟩, ⟨2,1968⟩, ⟨2,1976⟩, ⟨2,1984⟩, ⟨2,1992⟩, ⟨2,2000⟩, ⟨2,2008⟩, ⟨2,2016⟩, ⟨2,2024⟩, ⟨2,2032⟩, ⟨2,2040⟩, ⟨2,2184⟩, ⟨2,2200⟩, ⟨2,2216⟩, ⟨2,2232⟩, ⟨2,2248⟩, ⟨2,2264⟩, ⟨2,2280⟩, ⟨2,2296⟩]
theorem m01Block10_checked : checkPreparedRoutes base 1 entries m01Block10 = true := by decide +kernel
def m01Block11 : List DownUpDescriptor := [⟨2,2440⟩, ⟨2,2456⟩, ⟨2,2472⟩, ⟨2,2488⟩, ⟨2,2504⟩, ⟨2,2520⟩, ⟨2,2536⟩, ⟨2,2552⟩, ⟨2,2696⟩, ⟨2,2712⟩, ⟨2,2728⟩, ⟨2,2744⟩, ⟨2,2760⟩, ⟨2,2776⟩, ⟨2,2792⟩, ⟨2,2808⟩, ⟨2,2952⟩, ⟨2,2968⟩, ⟨2,2984⟩, ⟨2,3000⟩, ⟨2,3016⟩, ⟨2,3032⟩, ⟨2,3048⟩, ⟨2,3064⟩]
theorem m01Block11_checked : checkPreparedRoutes base 1 entries m01Block11 = true := by decide +kernel
def m01Block12 : List DownUpDescriptor := [⟨2,3208⟩, ⟨2,3224⟩, ⟨2,3240⟩, ⟨2,3256⟩, ⟨2,3272⟩, ⟨2,3288⟩, ⟨2,3304⟩, ⟨2,3320⟩, ⟨2,3464⟩, ⟨2,3480⟩, ⟨2,3496⟩, ⟨2,3512⟩, ⟨2,3528⟩, ⟨2,3544⟩, ⟨2,3560⟩, ⟨2,3576⟩, ⟨2,3720⟩, ⟨2,3736⟩, ⟨2,3752⟩, ⟨2,3768⟩, ⟨2,3784⟩, ⟨2,3800⟩, ⟨2,3816⟩, ⟨2,3832⟩]
theorem m01Block12_checked : checkPreparedRoutes base 1 entries m01Block12 = true := by decide +kernel
def m01Block13 : List DownUpDescriptor := [⟨2,3976⟩, ⟨2,3992⟩, ⟨2,4008⟩, ⟨2,4024⟩, ⟨2,4040⟩, ⟨2,4056⟩, ⟨2,4072⟩, ⟨2,4088⟩, ⟨0,4090⟩]
theorem m01Block13_checked : checkPreparedRoutes base 1 entries m01Block13 = true := by decide +kernel
def m01 : List DownUpDescriptor := m01Block00 ++ m01Block01 ++ m01Block02 ++ m01Block03 ++ m01Block04 ++ m01Block05 ++ m01Block06 ++ m01Block07 ++ m01Block08 ++ m01Block09 ++ m01Block10 ++ m01Block11 ++ m01Block12 ++ m01Block13
theorem m01_proposals : knownProposals base ups downs 1 = m01 := by decide +kernel
theorem m01_covered : checkPreparedRoutes base 1 entries m01 = true :=
  by simp only [m01,checkPreparedRoutes_append,m01Block00_checked,m01Block01_checked,m01Block02_checked,m01Block03_checked,m01Block04_checked,m01Block05_checked,m01Block06_checked,m01Block07_checked,m01Block08_checked,m01Block09_checked,m01Block10_checked,m01Block11_checked,m01Block12_checked,m01Block13_checked,Bool.and_self]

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

def m11Block00 : List DownUpDescriptor := [⟨0,2184⟩, ⟨2,2184⟩]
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

end C078

namespace C079

def base : Rows := [2040, 4088, 120, 0, 0, 0, 0, 0, 0, 0, 0, 152]
def entries : List RouteWitness := [⟨[2040, 8184, 120, 0, 0, 0, 0, 0, 0, 0, 0, 152, 2016],1,[2040, 224, 120, 0, 0, 0, 0, 0, 0, 0, 0, 1944, 4090],[0, 12, 2, 5, 6, 3, 4, 7, 8, 9, 10, 1, 11]⟩, ⟨[2040, 8184, 120, 0, 0, 0, 0, 0, 0, 0, 0, 152, 1904],1,[2040, 1096, 120, 0, 0, 0, 0, 0, 0, 0, 0, 952, 4090],[0, 12, 2, 6, 3, 4, 5, 10, 7, 8, 9, 1, 11]⟩, ⟨[2040, 8184, 120, 0, 0, 0, 0, 0, 0, 0, 0, 152, 1896],1,[2040, 1096, 120, 0, 0, 0, 0, 0, 0, 0, 0, 952, 4090],[0, 12, 2, 3, 6, 4, 5, 10, 7, 8, 9, 1, 11]⟩]
def ups : List (Fin 12 × Fin 12) := []
def downs : List (Fin 12 × Fin 12) := [(11, 1)]
theorem ups_checked : upPairs base = ups := by decide +kernel
theorem downs_checked : downPairs base = downs := by decide +kernel
theorem verified : entries.all RouteWitness.verified = true := by decide +kernel
theorem resolved : entries.all (fun x => models.contains x.model) = true := by decide +kernel

def m00 : List DownUpDescriptor := []
theorem m00_proposals : knownProposals base ups downs 0 = m00 := by decide +kernel
theorem m00_covered : checkPreparedRoutes base 0 entries m00 = true :=
  rfl

def m01Block00 : List DownUpDescriptor := [⟨2,0⟩, ⟨2,8⟩, ⟨2,16⟩, ⟨2,24⟩, ⟨2,32⟩, ⟨2,40⟩, ⟨2,48⟩, ⟨2,56⟩, ⟨2,64⟩, ⟨2,72⟩, ⟨2,80⟩, ⟨2,88⟩, ⟨2,96⟩, ⟨2,104⟩, ⟨2,112⟩, ⟨2,120⟩, ⟨2,128⟩, ⟨2,136⟩, ⟨2,144⟩, ⟨2,152⟩, ⟨2,160⟩, ⟨2,168⟩, ⟨2,176⟩, ⟨2,184⟩]
theorem m01Block00_checked : checkPreparedRoutes base 1 entries m01Block00 = true := by decide +kernel
def m01Block01 : List DownUpDescriptor := [⟨2,192⟩, ⟨2,200⟩, ⟨2,208⟩, ⟨2,216⟩, ⟨2,224⟩, ⟨2,232⟩, ⟨2,240⟩, ⟨2,248⟩, ⟨2,256⟩, ⟨2,264⟩, ⟨2,272⟩, ⟨2,280⟩, ⟨2,288⟩, ⟨2,296⟩, ⟨2,304⟩, ⟨2,312⟩, ⟨2,320⟩, ⟨2,328⟩, ⟨2,336⟩, ⟨2,344⟩, ⟨2,352⟩, ⟨2,360⟩, ⟨2,368⟩, ⟨2,376⟩]
theorem m01Block01_checked : checkPreparedRoutes base 1 entries m01Block01 = true := by decide +kernel
def m01Block02 : List DownUpDescriptor := [⟨2,384⟩, ⟨2,392⟩, ⟨2,400⟩, ⟨2,408⟩, ⟨2,416⟩, ⟨2,424⟩, ⟨2,432⟩, ⟨2,440⟩, ⟨2,448⟩, ⟨2,456⟩, ⟨2,464⟩, ⟨2,472⟩, ⟨2,480⟩, ⟨2,488⟩, ⟨2,496⟩, ⟨2,504⟩, ⟨2,512⟩, ⟨2,520⟩, ⟨2,528⟩, ⟨2,536⟩, ⟨2,544⟩, ⟨2,552⟩, ⟨2,560⟩, ⟨2,568⟩]
theorem m01Block02_checked : checkPreparedRoutes base 1 entries m01Block02 = true := by decide +kernel
def m01Block03 : List DownUpDescriptor := [⟨2,576⟩, ⟨2,584⟩, ⟨2,592⟩, ⟨2,600⟩, ⟨2,608⟩, ⟨2,616⟩, ⟨2,624⟩, ⟨2,632⟩, ⟨2,640⟩, ⟨2,648⟩, ⟨2,656⟩, ⟨2,664⟩, ⟨2,672⟩, ⟨2,680⟩, ⟨2,688⟩, ⟨2,696⟩, ⟨2,704⟩, ⟨2,712⟩, ⟨2,720⟩, ⟨2,728⟩, ⟨2,736⟩, ⟨2,744⟩, ⟨2,752⟩, ⟨2,760⟩]
theorem m01Block03_checked : checkPreparedRoutes base 1 entries m01Block03 = true := by decide +kernel
def m01Block04 : List DownUpDescriptor := [⟨2,768⟩, ⟨2,776⟩, ⟨2,784⟩, ⟨2,792⟩, ⟨2,800⟩, ⟨2,808⟩, ⟨2,816⟩, ⟨2,824⟩, ⟨2,832⟩, ⟨2,840⟩, ⟨2,848⟩, ⟨2,856⟩, ⟨2,864⟩, ⟨2,872⟩, ⟨2,880⟩, ⟨2,888⟩, ⟨2,896⟩, ⟨2,904⟩, ⟨2,912⟩, ⟨2,920⟩, ⟨2,928⟩, ⟨2,936⟩, ⟨2,944⟩, ⟨2,952⟩]
theorem m01Block04_checked : checkPreparedRoutes base 1 entries m01Block04 = true := by decide +kernel
def m01Block05 : List DownUpDescriptor := [⟨2,960⟩, ⟨2,968⟩, ⟨2,976⟩, ⟨2,984⟩, ⟨2,992⟩, ⟨2,1000⟩, ⟨2,1008⟩, ⟨2,1016⟩, ⟨2,1024⟩, ⟨2,1032⟩, ⟨2,1040⟩, ⟨2,1048⟩, ⟨2,1056⟩, ⟨2,1064⟩, ⟨2,1072⟩, ⟨2,1080⟩, ⟨2,1088⟩, ⟨2,1096⟩, ⟨2,1104⟩, ⟨2,1112⟩, ⟨2,1120⟩, ⟨2,1128⟩, ⟨2,1136⟩, ⟨2,1144⟩]
theorem m01Block05_checked : checkPreparedRoutes base 1 entries m01Block05 = true := by decide +kernel
def m01Block06 : List DownUpDescriptor := [⟨2,1152⟩, ⟨2,1160⟩, ⟨2,1168⟩, ⟨2,1176⟩, ⟨2,1184⟩, ⟨2,1192⟩, ⟨2,1200⟩, ⟨2,1208⟩, ⟨2,1216⟩, ⟨2,1224⟩, ⟨2,1232⟩, ⟨2,1240⟩, ⟨2,1248⟩, ⟨2,1256⟩, ⟨2,1264⟩, ⟨2,1272⟩, ⟨2,1280⟩, ⟨2,1288⟩, ⟨2,1296⟩, ⟨2,1304⟩, ⟨2,1312⟩, ⟨2,1320⟩, ⟨2,1328⟩, ⟨2,1336⟩]
theorem m01Block06_checked : checkPreparedRoutes base 1 entries m01Block06 = true := by decide +kernel
def m01Block07 : List DownUpDescriptor := [⟨2,1344⟩, ⟨2,1352⟩, ⟨2,1360⟩, ⟨2,1368⟩, ⟨2,1376⟩, ⟨2,1384⟩, ⟨2,1392⟩, ⟨2,1400⟩, ⟨2,1408⟩, ⟨2,1416⟩, ⟨2,1424⟩, ⟨2,1432⟩, ⟨2,1440⟩, ⟨2,1448⟩, ⟨2,1456⟩, ⟨2,1464⟩, ⟨2,1472⟩, ⟨2,1480⟩, ⟨2,1488⟩, ⟨2,1496⟩, ⟨2,1504⟩, ⟨2,1512⟩, ⟨2,1520⟩, ⟨2,1528⟩]
theorem m01Block07_checked : checkPreparedRoutes base 1 entries m01Block07 = true := by decide +kernel
def m01Block08 : List DownUpDescriptor := [⟨2,1536⟩, ⟨2,1544⟩, ⟨2,1552⟩, ⟨2,1560⟩, ⟨2,1568⟩, ⟨2,1576⟩, ⟨2,1584⟩, ⟨2,1592⟩, ⟨2,1600⟩, ⟨2,1608⟩, ⟨2,1616⟩, ⟨2,1624⟩, ⟨2,1632⟩, ⟨2,1640⟩, ⟨2,1648⟩, ⟨2,1656⟩, ⟨2,1664⟩, ⟨2,1672⟩, ⟨2,1680⟩, ⟨2,1688⟩, ⟨2,1696⟩, ⟨2,1704⟩, ⟨2,1712⟩, ⟨2,1720⟩]
theorem m01Block08_checked : checkPreparedRoutes base 1 entries m01Block08 = true := by decide +kernel
def m01Block09 : List DownUpDescriptor := [⟨2,1728⟩, ⟨2,1736⟩, ⟨2,1744⟩, ⟨2,1752⟩, ⟨2,1760⟩, ⟨2,1768⟩, ⟨2,1776⟩, ⟨2,1784⟩, ⟨2,1792⟩, ⟨2,1800⟩, ⟨2,1808⟩, ⟨2,1816⟩, ⟨2,1824⟩, ⟨2,1832⟩, ⟨2,1840⟩, ⟨2,1848⟩, ⟨2,1856⟩, ⟨2,1864⟩, ⟨2,1872⟩, ⟨2,1880⟩, ⟨2,1888⟩, ⟨2,1896⟩, ⟨2,1904⟩, ⟨2,1912⟩]
theorem m01Block09_checked : checkPreparedRoutes base 1 entries m01Block09 = true := by decide +kernel
def m01Block10 : List DownUpDescriptor := [⟨2,1920⟩, ⟨2,1928⟩, ⟨2,1936⟩, ⟨2,1944⟩, ⟨2,1952⟩, ⟨2,1960⟩, ⟨2,1968⟩, ⟨2,1976⟩, ⟨2,1984⟩, ⟨2,1992⟩, ⟨2,2000⟩, ⟨2,2008⟩, ⟨2,2016⟩, ⟨2,2024⟩, ⟨2,2032⟩, ⟨2,2040⟩, ⟨2,2200⟩, ⟨2,2232⟩, ⟨2,2264⟩, ⟨2,2296⟩, ⟨2,2456⟩, ⟨2,2488⟩, ⟨2,2520⟩, ⟨2,2552⟩]
theorem m01Block10_checked : checkPreparedRoutes base 1 entries m01Block10 = true := by decide +kernel
def m01Block11 : List DownUpDescriptor := [⟨2,2712⟩, ⟨2,2744⟩, ⟨2,2776⟩, ⟨2,2808⟩, ⟨2,2968⟩, ⟨2,3000⟩, ⟨2,3032⟩, ⟨2,3064⟩, ⟨2,3224⟩, ⟨2,3256⟩, ⟨2,3288⟩, ⟨2,3320⟩, ⟨2,3480⟩, ⟨2,3512⟩, ⟨2,3544⟩, ⟨2,3576⟩, ⟨2,3736⟩, ⟨2,3768⟩, ⟨2,3800⟩, ⟨2,3832⟩, ⟨2,3992⟩, ⟨2,4024⟩, ⟨2,4056⟩, ⟨2,4088⟩]
theorem m01Block11_checked : checkPreparedRoutes base 1 entries m01Block11 = true := by decide +kernel
def m01Block12 : List DownUpDescriptor := [⟨0,4090⟩]
theorem m01Block12_checked : checkPreparedRoutes base 1 entries m01Block12 = true := by decide +kernel
def m01 : List DownUpDescriptor := m01Block00 ++ m01Block01 ++ m01Block02 ++ m01Block03 ++ m01Block04 ++ m01Block05 ++ m01Block06 ++ m01Block07 ++ m01Block08 ++ m01Block09 ++ m01Block10 ++ m01Block11 ++ m01Block12
theorem m01_proposals : knownProposals base ups downs 1 = m01 := by decide +kernel
theorem m01_covered : checkPreparedRoutes base 1 entries m01 = true :=
  by simp only [m01,checkPreparedRoutes_append,m01Block00_checked,m01Block01_checked,m01Block02_checked,m01Block03_checked,m01Block04_checked,m01Block05_checked,m01Block06_checked,m01Block07_checked,m01Block08_checked,m01Block09_checked,m01Block10_checked,m01Block11_checked,m01Block12_checked,Bool.and_self]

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

def m11Block00 : List DownUpDescriptor := [⟨0,2200⟩, ⟨2,2200⟩]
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

end C079

end ThirteenElevenCore.FinalRoutes.Prepared
