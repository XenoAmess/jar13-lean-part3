module

public import ThirteenTenCoreFinalSupport
public import ThirteenBeatAnchorPreparedRoutes
public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace ThirteenTenCore.FinalRoutes.Prepared

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace C022

def base : Rows := [4092, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1028]
def entries : List RouteWitness := [⟨[8188, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1028, 2040],0,[1028, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2040, 4093],[12, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 11]⟩]
def ups : List (Fin 12 × Fin 12) := []
def downs : List (Fin 12 × Fin 12) := [(10, 11), (11, 0)]
theorem ups_checked : upPairs base = ups := by decide +kernel
theorem downs_checked : downPairs base = downs := by decide +kernel
theorem verified : entries.all RouteWitness.verified = true := by decide +kernel
theorem resolved : entries.all (fun x => models.contains x.model) = true := by decide +kernel

def m00Block00 : List DownUpDescriptor := [⟨1,1024⟩, ⟨1,1028⟩, ⟨1,1032⟩, ⟨1,1036⟩, ⟨1,1040⟩, ⟨1,1044⟩, ⟨1,1048⟩, ⟨1,1052⟩, ⟨1,1056⟩, ⟨1,1060⟩, ⟨1,1064⟩, ⟨1,1068⟩, ⟨1,1072⟩, ⟨1,1076⟩, ⟨1,1080⟩, ⟨1,1084⟩, ⟨1,1088⟩, ⟨1,1092⟩, ⟨1,1096⟩, ⟨1,1100⟩, ⟨1,1104⟩, ⟨1,1108⟩, ⟨1,1112⟩, ⟨1,1116⟩]
theorem m00Block00_checked : checkPreparedRoutes base 0 entries m00Block00 = true := by decide +kernel
def m00Block01 : List DownUpDescriptor := [⟨1,1120⟩, ⟨1,1124⟩, ⟨1,1128⟩, ⟨1,1132⟩, ⟨1,1136⟩, ⟨1,1140⟩, ⟨1,1144⟩, ⟨1,1148⟩, ⟨1,1152⟩, ⟨1,1156⟩, ⟨1,1160⟩, ⟨1,1164⟩, ⟨1,1168⟩, ⟨1,1172⟩, ⟨1,1176⟩, ⟨1,1180⟩, ⟨1,1184⟩, ⟨1,1188⟩, ⟨1,1192⟩, ⟨1,1196⟩, ⟨1,1200⟩, ⟨1,1204⟩, ⟨1,1208⟩, ⟨1,1212⟩]
theorem m00Block01_checked : checkPreparedRoutes base 0 entries m00Block01 = true := by decide +kernel
def m00Block02 : List DownUpDescriptor := [⟨1,1216⟩, ⟨1,1220⟩, ⟨1,1224⟩, ⟨1,1228⟩, ⟨1,1232⟩, ⟨1,1236⟩, ⟨1,1240⟩, ⟨1,1244⟩, ⟨1,1248⟩, ⟨1,1252⟩, ⟨1,1256⟩, ⟨1,1260⟩, ⟨1,1264⟩, ⟨1,1268⟩, ⟨1,1272⟩, ⟨1,1276⟩, ⟨1,1280⟩, ⟨1,1284⟩, ⟨1,1288⟩, ⟨1,1292⟩, ⟨1,1296⟩, ⟨1,1300⟩, ⟨1,1304⟩, ⟨1,1308⟩]
theorem m00Block02_checked : checkPreparedRoutes base 0 entries m00Block02 = true := by decide +kernel
def m00Block03 : List DownUpDescriptor := [⟨1,1312⟩, ⟨1,1316⟩, ⟨1,1320⟩, ⟨1,1324⟩, ⟨1,1328⟩, ⟨1,1332⟩, ⟨1,1336⟩, ⟨1,1340⟩, ⟨1,1344⟩, ⟨1,1348⟩, ⟨1,1352⟩, ⟨1,1356⟩, ⟨1,1360⟩, ⟨1,1364⟩, ⟨1,1368⟩, ⟨1,1372⟩, ⟨1,1376⟩, ⟨1,1380⟩, ⟨1,1384⟩, ⟨1,1388⟩, ⟨1,1392⟩, ⟨1,1396⟩, ⟨1,1400⟩, ⟨1,1404⟩]
theorem m00Block03_checked : checkPreparedRoutes base 0 entries m00Block03 = true := by decide +kernel
def m00Block04 : List DownUpDescriptor := [⟨1,1408⟩, ⟨1,1412⟩, ⟨1,1416⟩, ⟨1,1420⟩, ⟨1,1424⟩, ⟨1,1428⟩, ⟨1,1432⟩, ⟨1,1436⟩, ⟨1,1440⟩, ⟨1,1444⟩, ⟨1,1448⟩, ⟨1,1452⟩, ⟨1,1456⟩, ⟨1,1460⟩, ⟨1,1464⟩, ⟨1,1468⟩, ⟨1,1472⟩, ⟨1,1476⟩, ⟨1,1480⟩, ⟨1,1484⟩, ⟨1,1488⟩, ⟨1,1492⟩, ⟨1,1496⟩, ⟨1,1500⟩]
theorem m00Block04_checked : checkPreparedRoutes base 0 entries m00Block04 = true := by decide +kernel
def m00Block05 : List DownUpDescriptor := [⟨1,1504⟩, ⟨1,1508⟩, ⟨1,1512⟩, ⟨1,1516⟩, ⟨1,1520⟩, ⟨1,1524⟩, ⟨1,1528⟩, ⟨1,1532⟩, ⟨1,1536⟩, ⟨1,1540⟩, ⟨1,1544⟩, ⟨1,1548⟩, ⟨1,1552⟩, ⟨1,1556⟩, ⟨1,1560⟩, ⟨1,1564⟩, ⟨1,1568⟩, ⟨1,1572⟩, ⟨1,1576⟩, ⟨1,1580⟩, ⟨1,1584⟩, ⟨1,1588⟩, ⟨1,1592⟩, ⟨1,1596⟩]
theorem m00Block05_checked : checkPreparedRoutes base 0 entries m00Block05 = true := by decide +kernel
def m00Block06 : List DownUpDescriptor := [⟨1,1600⟩, ⟨1,1604⟩, ⟨1,1608⟩, ⟨1,1612⟩, ⟨1,1616⟩, ⟨1,1620⟩, ⟨1,1624⟩, ⟨1,1628⟩, ⟨1,1632⟩, ⟨1,1636⟩, ⟨1,1640⟩, ⟨1,1644⟩, ⟨1,1648⟩, ⟨1,1652⟩, ⟨1,1656⟩, ⟨1,1660⟩, ⟨1,1664⟩, ⟨1,1668⟩, ⟨1,1672⟩, ⟨1,1676⟩, ⟨1,1680⟩, ⟨1,1684⟩, ⟨1,1688⟩, ⟨1,1692⟩]
theorem m00Block06_checked : checkPreparedRoutes base 0 entries m00Block06 = true := by decide +kernel
def m00Block07 : List DownUpDescriptor := [⟨1,1696⟩, ⟨1,1700⟩, ⟨1,1704⟩, ⟨1,1708⟩, ⟨1,1712⟩, ⟨1,1716⟩, ⟨1,1720⟩, ⟨1,1724⟩, ⟨1,1728⟩, ⟨1,1732⟩, ⟨1,1736⟩, ⟨1,1740⟩, ⟨1,1744⟩, ⟨1,1748⟩, ⟨1,1752⟩, ⟨1,1756⟩, ⟨1,1760⟩, ⟨1,1764⟩, ⟨1,1768⟩, ⟨1,1772⟩, ⟨1,1776⟩, ⟨1,1780⟩, ⟨1,1784⟩, ⟨1,1788⟩]
theorem m00Block07_checked : checkPreparedRoutes base 0 entries m00Block07 = true := by decide +kernel
def m00Block08 : List DownUpDescriptor := [⟨1,1792⟩, ⟨1,1796⟩, ⟨1,1800⟩, ⟨1,1804⟩, ⟨1,1808⟩, ⟨1,1812⟩, ⟨1,1816⟩, ⟨1,1820⟩, ⟨1,1824⟩, ⟨1,1828⟩, ⟨1,1832⟩, ⟨1,1836⟩, ⟨1,1840⟩, ⟨1,1844⟩, ⟨1,1848⟩, ⟨1,1852⟩, ⟨1,1856⟩, ⟨1,1860⟩, ⟨1,1864⟩, ⟨1,1868⟩, ⟨1,1872⟩, ⟨1,1876⟩, ⟨1,1880⟩, ⟨1,1884⟩]
theorem m00Block08_checked : checkPreparedRoutes base 0 entries m00Block08 = true := by decide +kernel
def m00Block09 : List DownUpDescriptor := [⟨1,1888⟩, ⟨1,1892⟩, ⟨1,1896⟩, ⟨1,1900⟩, ⟨1,1904⟩, ⟨1,1908⟩, ⟨1,1912⟩, ⟨1,1916⟩, ⟨1,1920⟩, ⟨1,1924⟩, ⟨1,1928⟩, ⟨1,1932⟩, ⟨1,1936⟩, ⟨1,1940⟩, ⟨1,1944⟩, ⟨1,1948⟩, ⟨1,1952⟩, ⟨1,1956⟩, ⟨1,1960⟩, ⟨1,1964⟩, ⟨1,1968⟩, ⟨1,1972⟩, ⟨1,1976⟩, ⟨1,1980⟩]
theorem m00Block09_checked : checkPreparedRoutes base 0 entries m00Block09 = true := by decide +kernel
def m00Block10 : List DownUpDescriptor := [⟨1,1984⟩, ⟨1,1988⟩, ⟨1,1992⟩, ⟨1,1996⟩, ⟨1,2000⟩, ⟨1,2004⟩, ⟨1,2008⟩, ⟨1,2012⟩, ⟨1,2016⟩, ⟨1,2020⟩, ⟨1,2024⟩, ⟨1,2028⟩, ⟨1,2032⟩, ⟨1,2036⟩, ⟨1,2040⟩, ⟨1,2044⟩]
theorem m00Block10_checked : checkPreparedRoutes base 0 entries m00Block10 = true := by decide +kernel
def m00 : List DownUpDescriptor := m00Block00 ++ m00Block01 ++ m00Block02 ++ m00Block03 ++ m00Block04 ++ m00Block05 ++ m00Block06 ++ m00Block07 ++ m00Block08 ++ m00Block09 ++ m00Block10
theorem m00_proposals : knownProposals base ups downs 0 = m00 := by decide +kernel
theorem m00_covered : checkPreparedRoutes base 0 entries m00 = true :=
  by simp only [m00,checkPreparedRoutes_append,m00Block00_checked,m00Block01_checked,m00Block02_checked,m00Block03_checked,m00Block04_checked,m00Block05_checked,m00Block06_checked,m00Block07_checked,m00Block08_checked,m00Block09_checked,m00Block10_checked,Bool.and_self]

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

def m11Block00 : List DownUpDescriptor := [⟨0,3076⟩, ⟨1,3076⟩]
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

end C022

namespace C023

def base : Rows := [4092, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1036]
def entries : List RouteWitness := [⟨[8188, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1036, 2032],0,[1792, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1276, 4093],[12, 1, 8, 9, 2, 3, 4, 5, 6, 7, 10, 0, 11]⟩]
def ups : List (Fin 12 × Fin 12) := []
def downs : List (Fin 12 × Fin 12) := [(10, 11), (11, 0)]
theorem ups_checked : upPairs base = ups := by decide +kernel
theorem downs_checked : downPairs base = downs := by decide +kernel
theorem verified : entries.all RouteWitness.verified = true := by decide +kernel
theorem resolved : entries.all (fun x => models.contains x.model) = true := by decide +kernel

def m00Block00 : List DownUpDescriptor := [⟨1,1024⟩, ⟨1,1028⟩, ⟨1,1032⟩, ⟨1,1036⟩, ⟨1,1040⟩, ⟨1,1044⟩, ⟨1,1048⟩, ⟨1,1052⟩, ⟨1,1056⟩, ⟨1,1060⟩, ⟨1,1064⟩, ⟨1,1068⟩, ⟨1,1072⟩, ⟨1,1076⟩, ⟨1,1080⟩, ⟨1,1084⟩, ⟨1,1088⟩, ⟨1,1092⟩, ⟨1,1096⟩, ⟨1,1100⟩, ⟨1,1104⟩, ⟨1,1108⟩, ⟨1,1112⟩, ⟨1,1116⟩]
theorem m00Block00_checked : checkPreparedRoutes base 0 entries m00Block00 = true := by decide +kernel
def m00Block01 : List DownUpDescriptor := [⟨1,1120⟩, ⟨1,1124⟩, ⟨1,1128⟩, ⟨1,1132⟩, ⟨1,1136⟩, ⟨1,1140⟩, ⟨1,1144⟩, ⟨1,1148⟩, ⟨1,1152⟩, ⟨1,1156⟩, ⟨1,1160⟩, ⟨1,1164⟩, ⟨1,1168⟩, ⟨1,1172⟩, ⟨1,1176⟩, ⟨1,1180⟩, ⟨1,1184⟩, ⟨1,1188⟩, ⟨1,1192⟩, ⟨1,1196⟩, ⟨1,1200⟩, ⟨1,1204⟩, ⟨1,1208⟩, ⟨1,1212⟩]
theorem m00Block01_checked : checkPreparedRoutes base 0 entries m00Block01 = true := by decide +kernel
def m00Block02 : List DownUpDescriptor := [⟨1,1216⟩, ⟨1,1220⟩, ⟨1,1224⟩, ⟨1,1228⟩, ⟨1,1232⟩, ⟨1,1236⟩, ⟨1,1240⟩, ⟨1,1244⟩, ⟨1,1248⟩, ⟨1,1252⟩, ⟨1,1256⟩, ⟨1,1260⟩, ⟨1,1264⟩, ⟨1,1268⟩, ⟨1,1272⟩, ⟨1,1276⟩, ⟨1,1280⟩, ⟨1,1284⟩, ⟨1,1288⟩, ⟨1,1292⟩, ⟨1,1296⟩, ⟨1,1300⟩, ⟨1,1304⟩, ⟨1,1308⟩]
theorem m00Block02_checked : checkPreparedRoutes base 0 entries m00Block02 = true := by decide +kernel
def m00Block03 : List DownUpDescriptor := [⟨1,1312⟩, ⟨1,1316⟩, ⟨1,1320⟩, ⟨1,1324⟩, ⟨1,1328⟩, ⟨1,1332⟩, ⟨1,1336⟩, ⟨1,1340⟩, ⟨1,1344⟩, ⟨1,1348⟩, ⟨1,1352⟩, ⟨1,1356⟩, ⟨1,1360⟩, ⟨1,1364⟩, ⟨1,1368⟩, ⟨1,1372⟩, ⟨1,1376⟩, ⟨1,1380⟩, ⟨1,1384⟩, ⟨1,1388⟩, ⟨1,1392⟩, ⟨1,1396⟩, ⟨1,1400⟩, ⟨1,1404⟩]
theorem m00Block03_checked : checkPreparedRoutes base 0 entries m00Block03 = true := by decide +kernel
def m00Block04 : List DownUpDescriptor := [⟨1,1408⟩, ⟨1,1412⟩, ⟨1,1416⟩, ⟨1,1420⟩, ⟨1,1424⟩, ⟨1,1428⟩, ⟨1,1432⟩, ⟨1,1436⟩, ⟨1,1440⟩, ⟨1,1444⟩, ⟨1,1448⟩, ⟨1,1452⟩, ⟨1,1456⟩, ⟨1,1460⟩, ⟨1,1464⟩, ⟨1,1468⟩, ⟨1,1472⟩, ⟨1,1476⟩, ⟨1,1480⟩, ⟨1,1484⟩, ⟨1,1488⟩, ⟨1,1492⟩, ⟨1,1496⟩, ⟨1,1500⟩]
theorem m00Block04_checked : checkPreparedRoutes base 0 entries m00Block04 = true := by decide +kernel
def m00Block05 : List DownUpDescriptor := [⟨1,1504⟩, ⟨1,1508⟩, ⟨1,1512⟩, ⟨1,1516⟩, ⟨1,1520⟩, ⟨1,1524⟩, ⟨1,1528⟩, ⟨1,1532⟩, ⟨1,1536⟩, ⟨1,1540⟩, ⟨1,1544⟩, ⟨1,1548⟩, ⟨1,1552⟩, ⟨1,1556⟩, ⟨1,1560⟩, ⟨1,1564⟩, ⟨1,1568⟩, ⟨1,1572⟩, ⟨1,1576⟩, ⟨1,1580⟩, ⟨1,1584⟩, ⟨1,1588⟩, ⟨1,1592⟩, ⟨1,1596⟩]
theorem m00Block05_checked : checkPreparedRoutes base 0 entries m00Block05 = true := by decide +kernel
def m00Block06 : List DownUpDescriptor := [⟨1,1600⟩, ⟨1,1604⟩, ⟨1,1608⟩, ⟨1,1612⟩, ⟨1,1616⟩, ⟨1,1620⟩, ⟨1,1624⟩, ⟨1,1628⟩, ⟨1,1632⟩, ⟨1,1636⟩, ⟨1,1640⟩, ⟨1,1644⟩, ⟨1,1648⟩, ⟨1,1652⟩, ⟨1,1656⟩, ⟨1,1660⟩, ⟨1,1664⟩, ⟨1,1668⟩, ⟨1,1672⟩, ⟨1,1676⟩, ⟨1,1680⟩, ⟨1,1684⟩, ⟨1,1688⟩, ⟨1,1692⟩]
theorem m00Block06_checked : checkPreparedRoutes base 0 entries m00Block06 = true := by decide +kernel
def m00Block07 : List DownUpDescriptor := [⟨1,1696⟩, ⟨1,1700⟩, ⟨1,1704⟩, ⟨1,1708⟩, ⟨1,1712⟩, ⟨1,1716⟩, ⟨1,1720⟩, ⟨1,1724⟩, ⟨1,1728⟩, ⟨1,1732⟩, ⟨1,1736⟩, ⟨1,1740⟩, ⟨1,1744⟩, ⟨1,1748⟩, ⟨1,1752⟩, ⟨1,1756⟩, ⟨1,1760⟩, ⟨1,1764⟩, ⟨1,1768⟩, ⟨1,1772⟩, ⟨1,1776⟩, ⟨1,1780⟩, ⟨1,1784⟩, ⟨1,1788⟩]
theorem m00Block07_checked : checkPreparedRoutes base 0 entries m00Block07 = true := by decide +kernel
def m00Block08 : List DownUpDescriptor := [⟨1,1792⟩, ⟨1,1796⟩, ⟨1,1800⟩, ⟨1,1804⟩, ⟨1,1808⟩, ⟨1,1812⟩, ⟨1,1816⟩, ⟨1,1820⟩, ⟨1,1824⟩, ⟨1,1828⟩, ⟨1,1832⟩, ⟨1,1836⟩, ⟨1,1840⟩, ⟨1,1844⟩, ⟨1,1848⟩, ⟨1,1852⟩, ⟨1,1856⟩, ⟨1,1860⟩, ⟨1,1864⟩, ⟨1,1868⟩, ⟨1,1872⟩, ⟨1,1876⟩, ⟨1,1880⟩, ⟨1,1884⟩]
theorem m00Block08_checked : checkPreparedRoutes base 0 entries m00Block08 = true := by decide +kernel
def m00Block09 : List DownUpDescriptor := [⟨1,1888⟩, ⟨1,1892⟩, ⟨1,1896⟩, ⟨1,1900⟩, ⟨1,1904⟩, ⟨1,1908⟩, ⟨1,1912⟩, ⟨1,1916⟩, ⟨1,1920⟩, ⟨1,1924⟩, ⟨1,1928⟩, ⟨1,1932⟩, ⟨1,1936⟩, ⟨1,1940⟩, ⟨1,1944⟩, ⟨1,1948⟩, ⟨1,1952⟩, ⟨1,1956⟩, ⟨1,1960⟩, ⟨1,1964⟩, ⟨1,1968⟩, ⟨1,1972⟩, ⟨1,1976⟩, ⟨1,1980⟩]
theorem m00Block09_checked : checkPreparedRoutes base 0 entries m00Block09 = true := by decide +kernel
def m00Block10 : List DownUpDescriptor := [⟨1,1984⟩, ⟨1,1988⟩, ⟨1,1992⟩, ⟨1,1996⟩, ⟨1,2000⟩, ⟨1,2004⟩, ⟨1,2008⟩, ⟨1,2012⟩, ⟨1,2016⟩, ⟨1,2020⟩, ⟨1,2024⟩, ⟨1,2028⟩, ⟨1,2032⟩, ⟨1,2036⟩, ⟨1,2040⟩, ⟨1,2044⟩]
theorem m00Block10_checked : checkPreparedRoutes base 0 entries m00Block10 = true := by decide +kernel
def m00 : List DownUpDescriptor := m00Block00 ++ m00Block01 ++ m00Block02 ++ m00Block03 ++ m00Block04 ++ m00Block05 ++ m00Block06 ++ m00Block07 ++ m00Block08 ++ m00Block09 ++ m00Block10
theorem m00_proposals : knownProposals base ups downs 0 = m00 := by decide +kernel
theorem m00_covered : checkPreparedRoutes base 0 entries m00 = true :=
  by simp only [m00,checkPreparedRoutes_append,m00Block00_checked,m00Block01_checked,m00Block02_checked,m00Block03_checked,m00Block04_checked,m00Block05_checked,m00Block06_checked,m00Block07_checked,m00Block08_checked,m00Block09_checked,m00Block10_checked,Bool.and_self]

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

def m11Block00 : List DownUpDescriptor := [⟨0,3084⟩, ⟨1,3084⟩]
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

end C023

end ThirteenTenCore.FinalRoutes.Prepared
