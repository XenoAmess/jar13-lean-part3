module

public import ThirteenTenCoreFinalSupport
public import ThirteenBeatAnchorPreparedRoutes
public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace ThirteenTenCore.FinalRoutes.Prepared

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace C096

def base : Rows := [4092, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 12]
def entries : List RouteWitness := []
def ups : List (Fin 12 × Fin 12) := []
def downs : List (Fin 12 × Fin 12) := [(10, 0), (11, 0)]
theorem ups_checked : upPairs base = ups := by decide +kernel
theorem downs_checked : downPairs base = downs := by decide +kernel
theorem verified : entries.all RouteWitness.verified = true := by decide +kernel
theorem resolved : entries.all (fun x => models.contains x.model) = true := by decide +kernel

def m00Block00 : List DownUpDescriptor := [⟨1,0⟩, ⟨1,4⟩, ⟨1,8⟩, ⟨1,12⟩, ⟨1,16⟩, ⟨1,20⟩, ⟨1,24⟩, ⟨1,28⟩, ⟨1,32⟩, ⟨1,36⟩, ⟨1,40⟩, ⟨1,44⟩, ⟨1,48⟩, ⟨1,52⟩, ⟨1,56⟩, ⟨1,60⟩, ⟨1,64⟩, ⟨1,68⟩, ⟨1,72⟩, ⟨1,76⟩, ⟨1,80⟩, ⟨1,84⟩, ⟨1,88⟩, ⟨1,92⟩]
theorem m00Block00_checked : checkPreparedRoutes base 0 entries m00Block00 = true := by decide +kernel
def m00Block01 : List DownUpDescriptor := [⟨1,96⟩, ⟨1,100⟩, ⟨1,104⟩, ⟨1,108⟩, ⟨1,112⟩, ⟨1,116⟩, ⟨1,120⟩, ⟨1,124⟩, ⟨1,128⟩, ⟨1,132⟩, ⟨1,136⟩, ⟨1,140⟩, ⟨1,144⟩, ⟨1,148⟩, ⟨1,152⟩, ⟨1,156⟩, ⟨1,160⟩, ⟨1,164⟩, ⟨1,168⟩, ⟨1,172⟩, ⟨1,176⟩, ⟨1,180⟩, ⟨1,184⟩, ⟨1,188⟩]
theorem m00Block01_checked : checkPreparedRoutes base 0 entries m00Block01 = true := by decide +kernel
def m00Block02 : List DownUpDescriptor := [⟨1,192⟩, ⟨1,196⟩, ⟨1,200⟩, ⟨1,204⟩, ⟨1,208⟩, ⟨1,212⟩, ⟨1,216⟩, ⟨1,220⟩, ⟨1,224⟩, ⟨1,228⟩, ⟨1,232⟩, ⟨1,236⟩, ⟨1,240⟩, ⟨1,244⟩, ⟨1,248⟩, ⟨1,252⟩, ⟨1,256⟩, ⟨1,260⟩, ⟨1,264⟩, ⟨1,268⟩, ⟨1,272⟩, ⟨1,276⟩, ⟨1,280⟩, ⟨1,284⟩]
theorem m00Block02_checked : checkPreparedRoutes base 0 entries m00Block02 = true := by decide +kernel
def m00Block03 : List DownUpDescriptor := [⟨1,288⟩, ⟨1,292⟩, ⟨1,296⟩, ⟨1,300⟩, ⟨1,304⟩, ⟨1,308⟩, ⟨1,312⟩, ⟨1,316⟩, ⟨1,320⟩, ⟨1,324⟩, ⟨1,328⟩, ⟨1,332⟩, ⟨1,336⟩, ⟨1,340⟩, ⟨1,344⟩, ⟨1,348⟩, ⟨1,352⟩, ⟨1,356⟩, ⟨1,360⟩, ⟨1,364⟩, ⟨1,368⟩, ⟨1,372⟩, ⟨1,376⟩, ⟨1,380⟩]
theorem m00Block03_checked : checkPreparedRoutes base 0 entries m00Block03 = true := by decide +kernel
def m00Block04 : List DownUpDescriptor := [⟨1,384⟩, ⟨1,388⟩, ⟨1,392⟩, ⟨1,396⟩, ⟨1,400⟩, ⟨1,404⟩, ⟨1,408⟩, ⟨1,412⟩, ⟨1,416⟩, ⟨1,420⟩, ⟨1,424⟩, ⟨1,428⟩, ⟨1,432⟩, ⟨1,436⟩, ⟨1,440⟩, ⟨1,444⟩, ⟨1,448⟩, ⟨1,452⟩, ⟨1,456⟩, ⟨1,460⟩, ⟨1,464⟩, ⟨1,468⟩, ⟨1,472⟩, ⟨1,476⟩]
theorem m00Block04_checked : checkPreparedRoutes base 0 entries m00Block04 = true := by decide +kernel
def m00Block05 : List DownUpDescriptor := [⟨1,480⟩, ⟨1,484⟩, ⟨1,488⟩, ⟨1,492⟩, ⟨1,496⟩, ⟨1,500⟩, ⟨1,504⟩, ⟨1,508⟩, ⟨1,512⟩, ⟨1,516⟩, ⟨1,520⟩, ⟨1,524⟩, ⟨1,528⟩, ⟨1,532⟩, ⟨1,536⟩, ⟨1,540⟩, ⟨1,544⟩, ⟨1,548⟩, ⟨1,552⟩, ⟨1,556⟩, ⟨1,560⟩, ⟨1,564⟩, ⟨1,568⟩, ⟨1,572⟩]
theorem m00Block05_checked : checkPreparedRoutes base 0 entries m00Block05 = true := by decide +kernel
def m00Block06 : List DownUpDescriptor := [⟨1,576⟩, ⟨1,580⟩, ⟨1,584⟩, ⟨1,588⟩, ⟨1,592⟩, ⟨1,596⟩, ⟨1,600⟩, ⟨1,604⟩, ⟨1,608⟩, ⟨1,612⟩, ⟨1,616⟩, ⟨1,620⟩, ⟨1,624⟩, ⟨1,628⟩, ⟨1,632⟩, ⟨1,636⟩, ⟨1,640⟩, ⟨1,644⟩, ⟨1,648⟩, ⟨1,652⟩, ⟨1,656⟩, ⟨1,660⟩, ⟨1,664⟩, ⟨1,668⟩]
theorem m00Block06_checked : checkPreparedRoutes base 0 entries m00Block06 = true := by decide +kernel
def m00Block07 : List DownUpDescriptor := [⟨1,672⟩, ⟨1,676⟩, ⟨1,680⟩, ⟨1,684⟩, ⟨1,688⟩, ⟨1,692⟩, ⟨1,696⟩, ⟨1,700⟩, ⟨1,704⟩, ⟨1,708⟩, ⟨1,712⟩, ⟨1,716⟩, ⟨1,720⟩, ⟨1,724⟩, ⟨1,728⟩, ⟨1,732⟩, ⟨1,736⟩, ⟨1,740⟩, ⟨1,744⟩, ⟨1,748⟩, ⟨1,752⟩, ⟨1,756⟩, ⟨1,760⟩, ⟨1,764⟩]
theorem m00Block07_checked : checkPreparedRoutes base 0 entries m00Block07 = true := by decide +kernel
def m00Block08 : List DownUpDescriptor := [⟨1,768⟩, ⟨1,772⟩, ⟨1,776⟩, ⟨1,780⟩, ⟨1,784⟩, ⟨1,788⟩, ⟨1,792⟩, ⟨1,796⟩, ⟨1,800⟩, ⟨1,804⟩, ⟨1,808⟩, ⟨1,812⟩, ⟨1,816⟩, ⟨1,820⟩, ⟨1,824⟩, ⟨1,828⟩, ⟨1,832⟩, ⟨1,836⟩, ⟨1,840⟩, ⟨1,844⟩, ⟨1,848⟩, ⟨1,852⟩, ⟨1,856⟩, ⟨1,860⟩]
theorem m00Block08_checked : checkPreparedRoutes base 0 entries m00Block08 = true := by decide +kernel
def m00Block09 : List DownUpDescriptor := [⟨1,864⟩, ⟨1,868⟩, ⟨1,872⟩, ⟨1,876⟩, ⟨1,880⟩, ⟨1,884⟩, ⟨1,888⟩, ⟨1,892⟩, ⟨1,896⟩, ⟨1,900⟩, ⟨1,904⟩, ⟨1,908⟩, ⟨1,912⟩, ⟨1,916⟩, ⟨1,920⟩, ⟨1,924⟩, ⟨1,928⟩, ⟨1,932⟩, ⟨1,936⟩, ⟨1,940⟩, ⟨1,944⟩, ⟨1,948⟩, ⟨1,952⟩, ⟨1,956⟩]
theorem m00Block09_checked : checkPreparedRoutes base 0 entries m00Block09 = true := by decide +kernel
def m00Block10 : List DownUpDescriptor := [⟨1,960⟩, ⟨1,964⟩, ⟨1,968⟩, ⟨1,972⟩, ⟨1,976⟩, ⟨1,980⟩, ⟨1,984⟩, ⟨1,988⟩, ⟨1,992⟩, ⟨1,996⟩, ⟨1,1000⟩, ⟨1,1004⟩, ⟨1,1008⟩, ⟨1,1012⟩, ⟨1,1016⟩, ⟨1,1020⟩, ⟨1,1036⟩, ⟨1,1052⟩, ⟨1,1068⟩, ⟨1,1084⟩, ⟨1,1100⟩, ⟨1,1116⟩, ⟨1,1132⟩, ⟨1,1148⟩]
theorem m00Block10_checked : checkPreparedRoutes base 0 entries m00Block10 = true := by decide +kernel
def m00Block11 : List DownUpDescriptor := [⟨1,1164⟩, ⟨1,1180⟩, ⟨1,1196⟩, ⟨1,1212⟩, ⟨1,1228⟩, ⟨1,1244⟩, ⟨1,1260⟩, ⟨1,1276⟩, ⟨1,1292⟩, ⟨1,1308⟩, ⟨1,1324⟩, ⟨1,1340⟩, ⟨1,1356⟩, ⟨1,1372⟩, ⟨1,1388⟩, ⟨1,1404⟩, ⟨1,1420⟩, ⟨1,1436⟩, ⟨1,1452⟩, ⟨1,1468⟩, ⟨1,1484⟩, ⟨1,1500⟩, ⟨1,1516⟩, ⟨1,1532⟩]
theorem m00Block11_checked : checkPreparedRoutes base 0 entries m00Block11 = true := by decide +kernel
def m00Block12 : List DownUpDescriptor := [⟨1,1548⟩, ⟨1,1564⟩, ⟨1,1580⟩, ⟨1,1596⟩, ⟨1,1612⟩, ⟨1,1628⟩, ⟨1,1644⟩, ⟨1,1660⟩, ⟨1,1676⟩, ⟨1,1692⟩, ⟨1,1708⟩, ⟨1,1724⟩, ⟨1,1740⟩, ⟨1,1756⟩, ⟨1,1772⟩, ⟨1,1788⟩, ⟨1,1804⟩, ⟨1,1820⟩, ⟨1,1836⟩, ⟨1,1852⟩, ⟨1,1868⟩, ⟨1,1884⟩, ⟨1,1900⟩, ⟨1,1916⟩]
theorem m00Block12_checked : checkPreparedRoutes base 0 entries m00Block12 = true := by decide +kernel
def m00Block13 : List DownUpDescriptor := [⟨1,1932⟩, ⟨1,1948⟩, ⟨1,1964⟩, ⟨1,1980⟩, ⟨1,1996⟩, ⟨1,2012⟩, ⟨1,2028⟩, ⟨1,2044⟩, ⟨1,2060⟩, ⟨1,2076⟩, ⟨1,2092⟩, ⟨1,2108⟩, ⟨1,2124⟩, ⟨1,2140⟩, ⟨1,2156⟩, ⟨1,2172⟩, ⟨1,2188⟩, ⟨1,2204⟩, ⟨1,2220⟩, ⟨1,2236⟩, ⟨1,2252⟩, ⟨1,2268⟩, ⟨1,2284⟩, ⟨1,2300⟩]
theorem m00Block13_checked : checkPreparedRoutes base 0 entries m00Block13 = true := by decide +kernel
def m00Block14 : List DownUpDescriptor := [⟨1,2316⟩, ⟨1,2332⟩, ⟨1,2348⟩, ⟨1,2364⟩, ⟨1,2380⟩, ⟨1,2396⟩, ⟨1,2412⟩, ⟨1,2428⟩, ⟨1,2444⟩, ⟨1,2460⟩, ⟨1,2476⟩, ⟨1,2492⟩, ⟨1,2508⟩, ⟨1,2524⟩, ⟨1,2540⟩, ⟨1,2556⟩, ⟨1,2572⟩, ⟨1,2588⟩, ⟨1,2604⟩, ⟨1,2620⟩, ⟨1,2636⟩, ⟨1,2652⟩, ⟨1,2668⟩, ⟨1,2684⟩]
theorem m00Block14_checked : checkPreparedRoutes base 0 entries m00Block14 = true := by decide +kernel
def m00Block15 : List DownUpDescriptor := [⟨1,2700⟩, ⟨1,2716⟩, ⟨1,2732⟩, ⟨1,2748⟩, ⟨1,2764⟩, ⟨1,2780⟩, ⟨1,2796⟩, ⟨1,2812⟩, ⟨1,2828⟩, ⟨1,2844⟩, ⟨1,2860⟩, ⟨1,2876⟩, ⟨1,2892⟩, ⟨1,2908⟩, ⟨1,2924⟩, ⟨1,2940⟩, ⟨1,2956⟩, ⟨1,2972⟩, ⟨1,2988⟩, ⟨1,3004⟩, ⟨1,3020⟩, ⟨1,3036⟩, ⟨1,3052⟩, ⟨1,3068⟩]
theorem m00Block15_checked : checkPreparedRoutes base 0 entries m00Block15 = true := by decide +kernel
def m00Block16 : List DownUpDescriptor := [⟨1,3084⟩, ⟨1,3100⟩, ⟨1,3116⟩, ⟨1,3132⟩, ⟨1,3148⟩, ⟨1,3164⟩, ⟨1,3180⟩, ⟨1,3196⟩, ⟨1,3212⟩, ⟨1,3228⟩, ⟨1,3244⟩, ⟨1,3260⟩, ⟨1,3276⟩, ⟨1,3292⟩, ⟨1,3308⟩, ⟨1,3324⟩, ⟨1,3340⟩, ⟨1,3356⟩, ⟨1,3372⟩, ⟨1,3388⟩, ⟨1,3404⟩, ⟨1,3420⟩, ⟨1,3436⟩, ⟨1,3452⟩]
theorem m00Block16_checked : checkPreparedRoutes base 0 entries m00Block16 = true := by decide +kernel
def m00Block17 : List DownUpDescriptor := [⟨1,3468⟩, ⟨1,3484⟩, ⟨1,3500⟩, ⟨1,3516⟩, ⟨1,3532⟩, ⟨1,3548⟩, ⟨1,3564⟩, ⟨1,3580⟩, ⟨1,3596⟩, ⟨1,3612⟩, ⟨1,3628⟩, ⟨1,3644⟩, ⟨1,3660⟩, ⟨1,3676⟩, ⟨1,3692⟩, ⟨1,3708⟩, ⟨1,3724⟩, ⟨1,3740⟩, ⟨1,3756⟩, ⟨1,3772⟩, ⟨1,3788⟩, ⟨1,3804⟩, ⟨1,3820⟩, ⟨1,3836⟩]
theorem m00Block17_checked : checkPreparedRoutes base 0 entries m00Block17 = true := by decide +kernel
def m00Block18 : List DownUpDescriptor := [⟨1,3852⟩, ⟨1,3868⟩, ⟨1,3884⟩, ⟨1,3900⟩, ⟨1,3916⟩, ⟨1,3932⟩, ⟨1,3948⟩, ⟨1,3964⟩, ⟨1,3980⟩, ⟨1,3996⟩, ⟨1,4012⟩, ⟨1,4028⟩, ⟨1,4044⟩, ⟨1,4060⟩, ⟨1,4076⟩, ⟨1,4092⟩, ⟨0,4093⟩]
theorem m00Block18_checked : checkPreparedRoutes base 0 entries m00Block18 = true := by decide +kernel
def m00 : List DownUpDescriptor := m00Block00 ++ m00Block01 ++ m00Block02 ++ m00Block03 ++ m00Block04 ++ m00Block05 ++ m00Block06 ++ m00Block07 ++ m00Block08 ++ m00Block09 ++ m00Block10 ++ m00Block11 ++ m00Block12 ++ m00Block13 ++ m00Block14 ++ m00Block15 ++ m00Block16 ++ m00Block17 ++ m00Block18
theorem m00_proposals : knownProposals base ups downs 0 = m00 := by decide +kernel
theorem m00_covered : checkPreparedRoutes base 0 entries m00 = true :=
  by simp only [m00,checkPreparedRoutes_append,m00Block00_checked,m00Block01_checked,m00Block02_checked,m00Block03_checked,m00Block04_checked,m00Block05_checked,m00Block06_checked,m00Block07_checked,m00Block08_checked,m00Block09_checked,m00Block10_checked,m00Block11_checked,m00Block12_checked,m00Block13_checked,m00Block14_checked,m00Block15_checked,m00Block16_checked,m00Block17_checked,m00Block18_checked,Bool.and_self]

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

def m11 : List DownUpDescriptor := []
theorem m11_proposals : knownProposals base ups downs 11 = m11 := by decide +kernel
theorem m11_covered : checkPreparedRoutes base 11 entries m11 = true :=
  rfl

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

end C096

namespace C097

def base : Rows := [4092, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 20]
def entries : List RouteWitness := [⟨[8188, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 20, 1008],0,[20, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1008, 4093],[12, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 11]⟩, ⟨[8188, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 20, 1000],0,[20, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1008, 4093],[12, 1, 2, 4, 3, 5, 6, 7, 8, 9, 0, 10, 11]⟩, ⟨[8188, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 20, 996],0,[516, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 500, 4093],[12, 1, 2, 3, 9, 4, 5, 6, 7, 8, 10, 0, 11]⟩]
def ups : List (Fin 12 × Fin 12) := []
def downs : List (Fin 12 × Fin 12) := [(10, 0), (11, 0)]
theorem ups_checked : upPairs base = ups := by decide +kernel
theorem downs_checked : downPairs base = downs := by decide +kernel
theorem verified : entries.all RouteWitness.verified = true := by decide +kernel
theorem resolved : entries.all (fun x => models.contains x.model) = true := by decide +kernel

def m00Block00 : List DownUpDescriptor := [⟨1,0⟩, ⟨1,4⟩, ⟨1,8⟩, ⟨1,12⟩, ⟨1,16⟩, ⟨1,20⟩, ⟨1,24⟩, ⟨1,28⟩, ⟨1,32⟩, ⟨1,36⟩, ⟨1,40⟩, ⟨1,44⟩, ⟨1,48⟩, ⟨1,52⟩, ⟨1,56⟩, ⟨1,60⟩, ⟨1,64⟩, ⟨1,68⟩, ⟨1,72⟩, ⟨1,76⟩, ⟨1,80⟩, ⟨1,84⟩, ⟨1,88⟩, ⟨1,92⟩]
theorem m00Block00_checked : checkPreparedRoutes base 0 entries m00Block00 = true := by decide +kernel
def m00Block01 : List DownUpDescriptor := [⟨1,96⟩, ⟨1,100⟩, ⟨1,104⟩, ⟨1,108⟩, ⟨1,112⟩, ⟨1,116⟩, ⟨1,120⟩, ⟨1,124⟩, ⟨1,128⟩, ⟨1,132⟩, ⟨1,136⟩, ⟨1,140⟩, ⟨1,144⟩, ⟨1,148⟩, ⟨1,152⟩, ⟨1,156⟩, ⟨1,160⟩, ⟨1,164⟩, ⟨1,168⟩, ⟨1,172⟩, ⟨1,176⟩, ⟨1,180⟩, ⟨1,184⟩, ⟨1,188⟩]
theorem m00Block01_checked : checkPreparedRoutes base 0 entries m00Block01 = true := by decide +kernel
def m00Block02 : List DownUpDescriptor := [⟨1,192⟩, ⟨1,196⟩, ⟨1,200⟩, ⟨1,204⟩, ⟨1,208⟩, ⟨1,212⟩, ⟨1,216⟩, ⟨1,220⟩, ⟨1,224⟩, ⟨1,228⟩, ⟨1,232⟩, ⟨1,236⟩, ⟨1,240⟩, ⟨1,244⟩, ⟨1,248⟩, ⟨1,252⟩, ⟨1,256⟩, ⟨1,260⟩, ⟨1,264⟩, ⟨1,268⟩, ⟨1,272⟩, ⟨1,276⟩, ⟨1,280⟩, ⟨1,284⟩]
theorem m00Block02_checked : checkPreparedRoutes base 0 entries m00Block02 = true := by decide +kernel
def m00Block03 : List DownUpDescriptor := [⟨1,288⟩, ⟨1,292⟩, ⟨1,296⟩, ⟨1,300⟩, ⟨1,304⟩, ⟨1,308⟩, ⟨1,312⟩, ⟨1,316⟩, ⟨1,320⟩, ⟨1,324⟩, ⟨1,328⟩, ⟨1,332⟩, ⟨1,336⟩, ⟨1,340⟩, ⟨1,344⟩, ⟨1,348⟩, ⟨1,352⟩, ⟨1,356⟩, ⟨1,360⟩, ⟨1,364⟩, ⟨1,368⟩, ⟨1,372⟩, ⟨1,376⟩, ⟨1,380⟩]
theorem m00Block03_checked : checkPreparedRoutes base 0 entries m00Block03 = true := by decide +kernel
def m00Block04 : List DownUpDescriptor := [⟨1,384⟩, ⟨1,388⟩, ⟨1,392⟩, ⟨1,396⟩, ⟨1,400⟩, ⟨1,404⟩, ⟨1,408⟩, ⟨1,412⟩, ⟨1,416⟩, ⟨1,420⟩, ⟨1,424⟩, ⟨1,428⟩, ⟨1,432⟩, ⟨1,436⟩, ⟨1,440⟩, ⟨1,444⟩, ⟨1,448⟩, ⟨1,452⟩, ⟨1,456⟩, ⟨1,460⟩, ⟨1,464⟩, ⟨1,468⟩, ⟨1,472⟩, ⟨1,476⟩]
theorem m00Block04_checked : checkPreparedRoutes base 0 entries m00Block04 = true := by decide +kernel
def m00Block05 : List DownUpDescriptor := [⟨1,480⟩, ⟨1,484⟩, ⟨1,488⟩, ⟨1,492⟩, ⟨1,496⟩, ⟨1,500⟩, ⟨1,504⟩, ⟨1,508⟩, ⟨1,512⟩, ⟨1,516⟩, ⟨1,520⟩, ⟨1,524⟩, ⟨1,528⟩, ⟨1,532⟩, ⟨1,536⟩, ⟨1,540⟩, ⟨1,544⟩, ⟨1,548⟩, ⟨1,552⟩, ⟨1,556⟩, ⟨1,560⟩, ⟨1,564⟩, ⟨1,568⟩, ⟨1,572⟩]
theorem m00Block05_checked : checkPreparedRoutes base 0 entries m00Block05 = true := by decide +kernel
def m00Block06 : List DownUpDescriptor := [⟨1,576⟩, ⟨1,580⟩, ⟨1,584⟩, ⟨1,588⟩, ⟨1,592⟩, ⟨1,596⟩, ⟨1,600⟩, ⟨1,604⟩, ⟨1,608⟩, ⟨1,612⟩, ⟨1,616⟩, ⟨1,620⟩, ⟨1,624⟩, ⟨1,628⟩, ⟨1,632⟩, ⟨1,636⟩, ⟨1,640⟩, ⟨1,644⟩, ⟨1,648⟩, ⟨1,652⟩, ⟨1,656⟩, ⟨1,660⟩, ⟨1,664⟩, ⟨1,668⟩]
theorem m00Block06_checked : checkPreparedRoutes base 0 entries m00Block06 = true := by decide +kernel
def m00Block07 : List DownUpDescriptor := [⟨1,672⟩, ⟨1,676⟩, ⟨1,680⟩, ⟨1,684⟩, ⟨1,688⟩, ⟨1,692⟩, ⟨1,696⟩, ⟨1,700⟩, ⟨1,704⟩, ⟨1,708⟩, ⟨1,712⟩, ⟨1,716⟩, ⟨1,720⟩, ⟨1,724⟩, ⟨1,728⟩, ⟨1,732⟩, ⟨1,736⟩, ⟨1,740⟩, ⟨1,744⟩, ⟨1,748⟩, ⟨1,752⟩, ⟨1,756⟩, ⟨1,760⟩, ⟨1,764⟩]
theorem m00Block07_checked : checkPreparedRoutes base 0 entries m00Block07 = true := by decide +kernel
def m00Block08 : List DownUpDescriptor := [⟨1,768⟩, ⟨1,772⟩, ⟨1,776⟩, ⟨1,780⟩, ⟨1,784⟩, ⟨1,788⟩, ⟨1,792⟩, ⟨1,796⟩, ⟨1,800⟩, ⟨1,804⟩, ⟨1,808⟩, ⟨1,812⟩, ⟨1,816⟩, ⟨1,820⟩, ⟨1,824⟩, ⟨1,828⟩, ⟨1,832⟩, ⟨1,836⟩, ⟨1,840⟩, ⟨1,844⟩, ⟨1,848⟩, ⟨1,852⟩, ⟨1,856⟩, ⟨1,860⟩]
theorem m00Block08_checked : checkPreparedRoutes base 0 entries m00Block08 = true := by decide +kernel
def m00Block09 : List DownUpDescriptor := [⟨1,864⟩, ⟨1,868⟩, ⟨1,872⟩, ⟨1,876⟩, ⟨1,880⟩, ⟨1,884⟩, ⟨1,888⟩, ⟨1,892⟩, ⟨1,896⟩, ⟨1,900⟩, ⟨1,904⟩, ⟨1,908⟩, ⟨1,912⟩, ⟨1,916⟩, ⟨1,920⟩, ⟨1,924⟩, ⟨1,928⟩, ⟨1,932⟩, ⟨1,936⟩, ⟨1,940⟩, ⟨1,944⟩, ⟨1,948⟩, ⟨1,952⟩, ⟨1,956⟩]
theorem m00Block09_checked : checkPreparedRoutes base 0 entries m00Block09 = true := by decide +kernel
def m00Block10 : List DownUpDescriptor := [⟨1,960⟩, ⟨1,964⟩, ⟨1,968⟩, ⟨1,972⟩, ⟨1,976⟩, ⟨1,980⟩, ⟨1,984⟩, ⟨1,988⟩, ⟨1,992⟩, ⟨1,996⟩, ⟨1,1000⟩, ⟨1,1004⟩, ⟨1,1008⟩, ⟨1,1012⟩, ⟨1,1016⟩, ⟨1,1020⟩, ⟨1,1036⟩, ⟨1,1052⟩, ⟨1,1068⟩, ⟨1,1084⟩, ⟨1,1100⟩, ⟨1,1116⟩, ⟨1,1132⟩, ⟨1,1148⟩]
theorem m00Block10_checked : checkPreparedRoutes base 0 entries m00Block10 = true := by decide +kernel
def m00Block11 : List DownUpDescriptor := [⟨1,1164⟩, ⟨1,1180⟩, ⟨1,1196⟩, ⟨1,1212⟩, ⟨1,1228⟩, ⟨1,1244⟩, ⟨1,1260⟩, ⟨1,1276⟩, ⟨1,1292⟩, ⟨1,1308⟩, ⟨1,1324⟩, ⟨1,1340⟩, ⟨1,1356⟩, ⟨1,1372⟩, ⟨1,1388⟩, ⟨1,1404⟩, ⟨1,1420⟩, ⟨1,1436⟩, ⟨1,1452⟩, ⟨1,1468⟩, ⟨1,1484⟩, ⟨1,1500⟩, ⟨1,1516⟩, ⟨1,1532⟩]
theorem m00Block11_checked : checkPreparedRoutes base 0 entries m00Block11 = true := by decide +kernel
def m00Block12 : List DownUpDescriptor := [⟨1,1548⟩, ⟨1,1564⟩, ⟨1,1580⟩, ⟨1,1596⟩, ⟨1,1612⟩, ⟨1,1628⟩, ⟨1,1644⟩, ⟨1,1660⟩, ⟨1,1676⟩, ⟨1,1692⟩, ⟨1,1708⟩, ⟨1,1724⟩, ⟨1,1740⟩, ⟨1,1756⟩, ⟨1,1772⟩, ⟨1,1788⟩, ⟨1,1804⟩, ⟨1,1820⟩, ⟨1,1836⟩, ⟨1,1852⟩, ⟨1,1868⟩, ⟨1,1884⟩, ⟨1,1900⟩, ⟨1,1916⟩]
theorem m00Block12_checked : checkPreparedRoutes base 0 entries m00Block12 = true := by decide +kernel
def m00Block13 : List DownUpDescriptor := [⟨1,1932⟩, ⟨1,1948⟩, ⟨1,1964⟩, ⟨1,1980⟩, ⟨1,1996⟩, ⟨1,2012⟩, ⟨1,2028⟩, ⟨1,2044⟩, ⟨1,2068⟩, ⟨1,2076⟩, ⟨1,2100⟩, ⟨1,2108⟩, ⟨1,2132⟩, ⟨1,2140⟩, ⟨1,2164⟩, ⟨1,2172⟩, ⟨1,2196⟩, ⟨1,2204⟩, ⟨1,2228⟩, ⟨1,2236⟩, ⟨1,2260⟩, ⟨1,2268⟩, ⟨1,2292⟩, ⟨1,2300⟩]
theorem m00Block13_checked : checkPreparedRoutes base 0 entries m00Block13 = true := by decide +kernel
def m00Block14 : List DownUpDescriptor := [⟨1,2324⟩, ⟨1,2332⟩, ⟨1,2356⟩, ⟨1,2364⟩, ⟨1,2388⟩, ⟨1,2396⟩, ⟨1,2420⟩, ⟨1,2428⟩, ⟨1,2452⟩, ⟨1,2460⟩, ⟨1,2484⟩, ⟨1,2492⟩, ⟨1,2516⟩, ⟨1,2524⟩, ⟨1,2548⟩, ⟨1,2556⟩, ⟨1,2580⟩, ⟨1,2588⟩, ⟨1,2612⟩, ⟨1,2620⟩, ⟨1,2644⟩, ⟨1,2652⟩, ⟨1,2676⟩, ⟨1,2684⟩]
theorem m00Block14_checked : checkPreparedRoutes base 0 entries m00Block14 = true := by decide +kernel
def m00Block15 : List DownUpDescriptor := [⟨1,2708⟩, ⟨1,2716⟩, ⟨1,2740⟩, ⟨1,2748⟩, ⟨1,2772⟩, ⟨1,2780⟩, ⟨1,2804⟩, ⟨1,2812⟩, ⟨1,2836⟩, ⟨1,2844⟩, ⟨1,2868⟩, ⟨1,2876⟩, ⟨1,2900⟩, ⟨1,2908⟩, ⟨1,2932⟩, ⟨1,2940⟩, ⟨1,2964⟩, ⟨1,2972⟩, ⟨1,2996⟩, ⟨1,3004⟩, ⟨1,3028⟩, ⟨1,3036⟩, ⟨1,3060⟩, ⟨1,3068⟩]
theorem m00Block15_checked : checkPreparedRoutes base 0 entries m00Block15 = true := by decide +kernel
def m00Block16 : List DownUpDescriptor := [⟨1,3100⟩, ⟨1,3132⟩, ⟨1,3164⟩, ⟨1,3196⟩, ⟨1,3228⟩, ⟨1,3260⟩, ⟨1,3292⟩, ⟨1,3324⟩, ⟨1,3356⟩, ⟨1,3388⟩, ⟨1,3420⟩, ⟨1,3452⟩, ⟨1,3484⟩, ⟨1,3516⟩, ⟨1,3548⟩, ⟨1,3580⟩, ⟨1,3612⟩, ⟨1,3644⟩, ⟨1,3676⟩, ⟨1,3708⟩, ⟨1,3740⟩, ⟨1,3772⟩, ⟨1,3804⟩, ⟨1,3836⟩]
theorem m00Block16_checked : checkPreparedRoutes base 0 entries m00Block16 = true := by decide +kernel
def m00Block17 : List DownUpDescriptor := [⟨1,3868⟩, ⟨1,3900⟩, ⟨1,3932⟩, ⟨1,3964⟩, ⟨1,3996⟩, ⟨1,4028⟩, ⟨1,4060⟩, ⟨1,4092⟩, ⟨0,4093⟩]
theorem m00Block17_checked : checkPreparedRoutes base 0 entries m00Block17 = true := by decide +kernel
def m00 : List DownUpDescriptor := m00Block00 ++ m00Block01 ++ m00Block02 ++ m00Block03 ++ m00Block04 ++ m00Block05 ++ m00Block06 ++ m00Block07 ++ m00Block08 ++ m00Block09 ++ m00Block10 ++ m00Block11 ++ m00Block12 ++ m00Block13 ++ m00Block14 ++ m00Block15 ++ m00Block16 ++ m00Block17
theorem m00_proposals : knownProposals base ups downs 0 = m00 := by decide +kernel
theorem m00_covered : checkPreparedRoutes base 0 entries m00 = true :=
  by simp only [m00,checkPreparedRoutes_append,m00Block00_checked,m00Block01_checked,m00Block02_checked,m00Block03_checked,m00Block04_checked,m00Block05_checked,m00Block06_checked,m00Block07_checked,m00Block08_checked,m00Block09_checked,m00Block10_checked,m00Block11_checked,m00Block12_checked,m00Block13_checked,m00Block14_checked,m00Block15_checked,m00Block16_checked,m00Block17_checked,Bool.and_self]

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

def m11 : List DownUpDescriptor := []
theorem m11_proposals : knownProposals base ups downs 11 = m11 := by decide +kernel
theorem m11_covered : checkPreparedRoutes base 11 entries m11 = true :=
  rfl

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

end C097

end ThirteenTenCore.FinalRoutes.Prepared
