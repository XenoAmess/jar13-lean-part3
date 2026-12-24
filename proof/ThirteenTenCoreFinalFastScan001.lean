module

public import ThirteenTenCoreFinalSupport
public import ThirteenBeatAnchorPreparedRoutes
public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace ThirteenTenCore.FinalRoutes.Prepared

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace C002

def base : Rows := [2044, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024]
def entries : List RouteWitness := []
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

def m10Block00 : List DownUpDescriptor := [⟨3073,0⟩, ⟨0,1024⟩, ⟨1,1024⟩, ⟨2048,1024⟩, ⟨2049,1024⟩]
theorem m10Block00_checked : checkPreparedRoutes base 10 entries m10Block00 = true := by decide +kernel
def m10 : List DownUpDescriptor := m10Block00
theorem m10_proposals : knownProposals base ups downs 10 = m10 := by decide +kernel
theorem m10_covered : checkPreparedRoutes base 10 entries m10 = true :=
  m10Block00_checked

def m11Block00 : List DownUpDescriptor := [⟨2048,0⟩, ⟨2048,1024⟩]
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

end C002

namespace C003

def base : Rows := [2044, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2045]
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

def m11Block00 : List DownUpDescriptor := [⟨2048,1024⟩, ⟨2048,1028⟩, ⟨2048,1032⟩, ⟨2048,1036⟩, ⟨2048,1040⟩, ⟨2048,1044⟩, ⟨2048,1048⟩, ⟨2048,1052⟩, ⟨2048,1056⟩, ⟨2048,1060⟩, ⟨2048,1064⟩, ⟨2048,1068⟩, ⟨2048,1072⟩, ⟨2048,1076⟩, ⟨2048,1080⟩, ⟨2048,1084⟩, ⟨2048,1088⟩, ⟨2048,1092⟩, ⟨2048,1096⟩, ⟨2048,1100⟩, ⟨2048,1104⟩, ⟨2048,1108⟩, ⟨2048,1112⟩, ⟨2048,1116⟩]
theorem m11Block00_checked : checkPreparedRoutes base 11 entries m11Block00 = true := by decide +kernel
def m11Block01 : List DownUpDescriptor := [⟨2048,1120⟩, ⟨2048,1124⟩, ⟨2048,1128⟩, ⟨2048,1132⟩, ⟨2048,1136⟩, ⟨2048,1140⟩, ⟨2048,1144⟩, ⟨2048,1148⟩, ⟨2048,1152⟩, ⟨2048,1156⟩, ⟨2048,1160⟩, ⟨2048,1164⟩, ⟨2048,1168⟩, ⟨2048,1172⟩, ⟨2048,1176⟩, ⟨2048,1180⟩, ⟨2048,1184⟩, ⟨2048,1188⟩, ⟨2048,1192⟩, ⟨2048,1196⟩, ⟨2048,1200⟩, ⟨2048,1204⟩, ⟨2048,1208⟩, ⟨2048,1212⟩]
theorem m11Block01_checked : checkPreparedRoutes base 11 entries m11Block01 = true := by decide +kernel
def m11Block02 : List DownUpDescriptor := [⟨2048,1216⟩, ⟨2048,1220⟩, ⟨2048,1224⟩, ⟨2048,1228⟩, ⟨2048,1232⟩, ⟨2048,1236⟩, ⟨2048,1240⟩, ⟨2048,1244⟩, ⟨2048,1248⟩, ⟨2048,1252⟩, ⟨2048,1256⟩, ⟨2048,1260⟩, ⟨2048,1264⟩, ⟨2048,1268⟩, ⟨2048,1272⟩, ⟨2048,1276⟩, ⟨2048,1280⟩, ⟨2048,1284⟩, ⟨2048,1288⟩, ⟨2048,1292⟩, ⟨2048,1296⟩, ⟨2048,1300⟩, ⟨2048,1304⟩, ⟨2048,1308⟩]
theorem m11Block02_checked : checkPreparedRoutes base 11 entries m11Block02 = true := by decide +kernel
def m11Block03 : List DownUpDescriptor := [⟨2048,1312⟩, ⟨2048,1316⟩, ⟨2048,1320⟩, ⟨2048,1324⟩, ⟨2048,1328⟩, ⟨2048,1332⟩, ⟨2048,1336⟩, ⟨2048,1340⟩, ⟨2048,1344⟩, ⟨2048,1348⟩, ⟨2048,1352⟩, ⟨2048,1356⟩, ⟨2048,1360⟩, ⟨2048,1364⟩, ⟨2048,1368⟩, ⟨2048,1372⟩, ⟨2048,1376⟩, ⟨2048,1380⟩, ⟨2048,1384⟩, ⟨2048,1388⟩, ⟨2048,1392⟩, ⟨2048,1396⟩, ⟨2048,1400⟩, ⟨2048,1404⟩]
theorem m11Block03_checked : checkPreparedRoutes base 11 entries m11Block03 = true := by decide +kernel
def m11Block04 : List DownUpDescriptor := [⟨2048,1408⟩, ⟨2048,1412⟩, ⟨2048,1416⟩, ⟨2048,1420⟩, ⟨2048,1424⟩, ⟨2048,1428⟩, ⟨2048,1432⟩, ⟨2048,1436⟩, ⟨2048,1440⟩, ⟨2048,1444⟩, ⟨2048,1448⟩, ⟨2048,1452⟩, ⟨2048,1456⟩, ⟨2048,1460⟩, ⟨2048,1464⟩, ⟨2048,1468⟩, ⟨2048,1472⟩, ⟨2048,1476⟩, ⟨2048,1480⟩, ⟨2048,1484⟩, ⟨2048,1488⟩, ⟨2048,1492⟩, ⟨2048,1496⟩, ⟨2048,1500⟩]
theorem m11Block04_checked : checkPreparedRoutes base 11 entries m11Block04 = true := by decide +kernel
def m11Block05 : List DownUpDescriptor := [⟨2048,1504⟩, ⟨2048,1508⟩, ⟨2048,1512⟩, ⟨2048,1516⟩, ⟨2048,1520⟩, ⟨2048,1524⟩, ⟨2048,1528⟩, ⟨2048,1532⟩, ⟨2048,1536⟩, ⟨2048,1540⟩, ⟨2048,1544⟩, ⟨2048,1548⟩, ⟨2048,1552⟩, ⟨2048,1556⟩, ⟨2048,1560⟩, ⟨2048,1564⟩, ⟨2048,1568⟩, ⟨2048,1572⟩, ⟨2048,1576⟩, ⟨2048,1580⟩, ⟨2048,1584⟩, ⟨2048,1588⟩, ⟨2048,1592⟩, ⟨2048,1596⟩]
theorem m11Block05_checked : checkPreparedRoutes base 11 entries m11Block05 = true := by decide +kernel
def m11Block06 : List DownUpDescriptor := [⟨2048,1600⟩, ⟨2048,1604⟩, ⟨2048,1608⟩, ⟨2048,1612⟩, ⟨2048,1616⟩, ⟨2048,1620⟩, ⟨2048,1624⟩, ⟨2048,1628⟩, ⟨2048,1632⟩, ⟨2048,1636⟩, ⟨2048,1640⟩, ⟨2048,1644⟩, ⟨2048,1648⟩, ⟨2048,1652⟩, ⟨2048,1656⟩, ⟨2048,1660⟩, ⟨2048,1664⟩, ⟨2048,1668⟩, ⟨2048,1672⟩, ⟨2048,1676⟩, ⟨2048,1680⟩, ⟨2048,1684⟩, ⟨2048,1688⟩, ⟨2048,1692⟩]
theorem m11Block06_checked : checkPreparedRoutes base 11 entries m11Block06 = true := by decide +kernel
def m11Block07 : List DownUpDescriptor := [⟨2048,1696⟩, ⟨2048,1700⟩, ⟨2048,1704⟩, ⟨2048,1708⟩, ⟨2048,1712⟩, ⟨2048,1716⟩, ⟨2048,1720⟩, ⟨2048,1724⟩, ⟨2048,1728⟩, ⟨2048,1732⟩, ⟨2048,1736⟩, ⟨2048,1740⟩, ⟨2048,1744⟩, ⟨2048,1748⟩, ⟨2048,1752⟩, ⟨2048,1756⟩, ⟨2048,1760⟩, ⟨2048,1764⟩, ⟨2048,1768⟩, ⟨2048,1772⟩, ⟨2048,1776⟩, ⟨2048,1780⟩, ⟨2048,1784⟩, ⟨2048,1788⟩]
theorem m11Block07_checked : checkPreparedRoutes base 11 entries m11Block07 = true := by decide +kernel
def m11Block08 : List DownUpDescriptor := [⟨2048,1792⟩, ⟨2048,1796⟩, ⟨2048,1800⟩, ⟨2048,1804⟩, ⟨2048,1808⟩, ⟨2048,1812⟩, ⟨2048,1816⟩, ⟨2048,1820⟩, ⟨2048,1824⟩, ⟨2048,1828⟩, ⟨2048,1832⟩, ⟨2048,1836⟩, ⟨2048,1840⟩, ⟨2048,1844⟩, ⟨2048,1848⟩, ⟨2048,1852⟩, ⟨2048,1856⟩, ⟨2048,1860⟩, ⟨2048,1864⟩, ⟨2048,1868⟩, ⟨2048,1872⟩, ⟨2048,1876⟩, ⟨2048,1880⟩, ⟨2048,1884⟩]
theorem m11Block08_checked : checkPreparedRoutes base 11 entries m11Block08 = true := by decide +kernel
def m11Block09 : List DownUpDescriptor := [⟨2048,1888⟩, ⟨2048,1892⟩, ⟨2048,1896⟩, ⟨2048,1900⟩, ⟨2048,1904⟩, ⟨2048,1908⟩, ⟨2048,1912⟩, ⟨2048,1916⟩, ⟨2048,1920⟩, ⟨2048,1924⟩, ⟨2048,1928⟩, ⟨2048,1932⟩, ⟨2048,1936⟩, ⟨2048,1940⟩, ⟨2048,1944⟩, ⟨2048,1948⟩, ⟨2048,1952⟩, ⟨2048,1956⟩, ⟨2048,1960⟩, ⟨2048,1964⟩, ⟨2048,1968⟩, ⟨2048,1972⟩, ⟨2048,1976⟩, ⟨2048,1980⟩]
theorem m11Block09_checked : checkPreparedRoutes base 11 entries m11Block09 = true := by decide +kernel
def m11Block10 : List DownUpDescriptor := [⟨2048,1984⟩, ⟨2048,1988⟩, ⟨2048,1992⟩, ⟨2048,1996⟩, ⟨2048,2000⟩, ⟨2048,2004⟩, ⟨2048,2008⟩, ⟨2048,2012⟩, ⟨2048,2016⟩, ⟨2048,2020⟩, ⟨2048,2024⟩, ⟨2048,2028⟩, ⟨2048,2032⟩, ⟨2048,2036⟩, ⟨2048,2040⟩, ⟨2048,2044⟩]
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

end C003

end ThirteenTenCore.FinalRoutes.Prepared
