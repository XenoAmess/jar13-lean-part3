module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05342To05354
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05354To05366
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05366To05378
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05378To05390
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05390To05402
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05402To05414
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05414To05426
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05426To05438
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05438To05450
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05450To05462
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05462To05474
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05474To05486
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05486To05498
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05498To05510
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05510To05522
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05522To05534
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05534To05546
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05546To05558
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05558To05570
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05570To05582
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05582To05594
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05594To05606
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05606To05618
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05618To05630
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05630To05642
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05642To05654
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05654To05666
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05666To05678
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05678To05690
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05690To05702
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05702To05714
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05714To05726
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05726To05738
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05738To05750
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05750To05762
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05762To05774
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05774To05786
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05786To05798
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05798To05810
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05810To05822
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05822To05834
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05834To05846
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt05846To05854

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover05342To05854

namespace Group000

def models : List (Nat × Rows) := [(14473, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05342.rows), (14480, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05343.rows), (14486, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05344.rows), (14490, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05345.rows), (14493, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05346.rows), (14508, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05347.rows), (14528, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05348.rows), (14545, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05349.rows), (14567, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05350.rows), (14569, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05351.rows), (14586, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05352.rows), (14597, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05353.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05342.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05343.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05344.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05345.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05346.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05347.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05348.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05349.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05350.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05351.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05352.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05353.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(14610, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05354.rows), (14655, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05355.rows), (14676, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05356.rows), (14714, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05357.rows), (14765, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05358.rows), (14781, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05359.rows), (14844, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05360.rows), (14989, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05361.rows), (15045, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05362.rows), (15085, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05363.rows), (15125, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05364.rows), (15273, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05365.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05354.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05355.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05356.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05357.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05358.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05359.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05360.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05361.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05362.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05363.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05364.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05365.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(15292, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05366.rows), (15296, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05367.rows), (15391, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05368.rows), (15472, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05369.rows), (15588, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05370.rows), (15597, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05371.rows), (15642, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05372.rows), (15771, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05373.rows), (16021, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05374.rows), (16075, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05375.rows), (16092, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05376.rows), (16129, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05377.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05366.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05367.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05368.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05369.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05370.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05371.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05372.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05373.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05374.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05375.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05376.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05377.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(16140, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05378.rows), (16145, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05379.rows), (16149, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05380.rows), (16226, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05381.rows), (16235, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05382.rows), (16331, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05383.rows), (16332, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05384.rows), (16351, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05385.rows), (16513, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05386.rows), (16514, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05387.rows), (16532, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05388.rows), (16535, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05389.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05378.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05379.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05380.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05381.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05382.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05383.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05384.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05385.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05386.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05387.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05388.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05389.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(16578, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05390.rows), (16616, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05391.rows), (16624, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05392.rows), (16630, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05393.rows), (16658, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05394.rows), (16676, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05395.rows), (16703, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05396.rows), (16893, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05397.rows), (17139, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05398.rows), (17140, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05399.rows), (17141, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05400.rows), (17455, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05401.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05390.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05391.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05392.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05393.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05394.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05395.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05396.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05397.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05398.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05399.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05400.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05401.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(17485, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05402.rows), (18252, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05403.rows), (18341, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05404.rows), (18354, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05405.rows), (18403, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05406.rows), (18426, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05407.rows), (18505, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05408.rows), (18686, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05409.rows), (18770, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05410.rows), (18798, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05411.rows), (18959, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05412.rows), (18962, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05413.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05402.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05403.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05404.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05405.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05406.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05407.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05408.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05409.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05410.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05411.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05412.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05413.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(1754, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05414.rows), (1859, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05415.rows), (1860, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05416.rows), (2684, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05417.rows), (2685, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05418.rows), (2709, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05419.rows), (2712, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05420.rows), (2732, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05421.rows), (2763, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05422.rows), (2781, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05423.rows), (2798, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05424.rows), (2799, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05425.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05414.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05415.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05416.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05417.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05418.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05419.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05420.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05421.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05422.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05423.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05424.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05425.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(2818, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05426.rows), (2876, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05427.rows), (2980, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05428.rows), (2985, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05429.rows), (2988, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05430.rows), (3096, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05431.rows), (3099, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05432.rows), (3108, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05433.rows), (3112, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05434.rows), (3121, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05435.rows), (3125, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05436.rows), (3132, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05437.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05426.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05427.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05428.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05429.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05430.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05431.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05432.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05433.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05434.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05435.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05436.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05437.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(3137, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05438.rows), (3276, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05439.rows), (3284, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05440.rows), (3287, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05441.rows), (3289, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05442.rows), (3457, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05443.rows), (3461, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05444.rows), (3475, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05445.rows), (3478, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05446.rows), (3618, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05447.rows), (3619, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05448.rows), (3622, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05449.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05438.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05439.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05440.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05441.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05442.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05443.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05444.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05445.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05446.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05447.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05448.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05449.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(3648, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05450.rows), (4124, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05451.rows), (4130, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05452.rows), (4138, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05453.rows), (4343, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05454.rows), (4349, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05455.rows), (4628, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05456.rows), (4637, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05457.rows), (4638, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05458.rows), (4640, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05459.rows), (4642, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05460.rows), (4656, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05461.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05450.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05451.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05452.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05453.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05454.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05455.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05456.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05457.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05458.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05459.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05460.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05461.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(4658, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05462.rows), (4665, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05463.rows), (4679, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05464.rows), (4680, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05465.rows), (4685, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05466.rows), (4701, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05467.rows), (4707, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05468.rows), (4934, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05469.rows), (4935, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05470.rows), (4940, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05471.rows), (4943, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05472.rows), (4945, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05473.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05462.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05463.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05464.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05465.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05466.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05467.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05468.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05469.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05470.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05471.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05472.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05473.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(5085, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05474.rows), (5088, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05475.rows), (5177, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05476.rows), (5288, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05477.rows), (5395, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05478.rows), (5398, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05479.rows), (5401, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05480.rows), (5412, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05481.rows), (5543, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05482.rows), (5560, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05483.rows), (5760, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05484.rows), (6105, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05485.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05474.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05475.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05476.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05477.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05478.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05479.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05480.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05481.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05482.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05483.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05484.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05485.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(6433, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05486.rows), (6444, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05487.rows), (6502, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05488.rows), (6516, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05489.rows), (6550, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05490.rows), (6630, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05491.rows), (6631, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05492.rows), (6640, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05493.rows), (6641, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05494.rows), (6642, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05495.rows), (6647, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05496.rows), (6653, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05497.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05486.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05487.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05488.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05489.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05490.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05491.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05492.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05493.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05494.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05495.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05496.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05497.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(6666, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05498.rows), (6667, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05499.rows), (6729, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05500.rows), (6732, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05501.rows), (6751, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05502.rows), (6768, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05503.rows), (6826, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05504.rows), (6828, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05505.rows), (6833, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05506.rows), (6896, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05507.rows), (6907, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05508.rows), (6915, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05509.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05498.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05499.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05500.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05501.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05502.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05503.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05504.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05505.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05506.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05507.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05508.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05509.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(6924, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05510.rows), (6926, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05511.rows), (6927, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05512.rows), (6967, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05513.rows), (6996, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05514.rows), (7032, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05515.rows), (7069, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05516.rows), (7101, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05517.rows), (7104, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05518.rows), (7130, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05519.rows), (7252, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05520.rows), (7253, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05521.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05510.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05511.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05512.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05513.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05514.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05515.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05516.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05517.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05518.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05519.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05520.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05521.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(7265, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05522.rows), (7275, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05523.rows), (7278, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05524.rows), (7330, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05525.rows), (7354, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05526.rows), (7382, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05527.rows), (7397, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05528.rows), (7504, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05529.rows), (7521, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05530.rows), (7543, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05531.rows), (7550, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05532.rows), (7554, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05533.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05522.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05523.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05524.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05525.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05526.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05527.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05528.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05529.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05530.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05531.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05532.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05533.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(7556, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05534.rows), (7592, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05535.rows), (7603, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05536.rows), (7657, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05537.rows), (7662, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05538.rows), (7684, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05539.rows), (7690, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05540.rows), (7836, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05541.rows), (7839, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05542.rows), (7853, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05543.rows), (8337, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05544.rows), (8665, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05545.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05534.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05535.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05536.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05537.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05538.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05539.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05540.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05541.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05542.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05543.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05544.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05545.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(8709, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05546.rows), (10484, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05547.rows), (10986, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05548.rows), (11479, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05549.rows), (11555, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05550.rows), (11559, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05551.rows), (11561, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05552.rows), (11598, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05553.rows), (11599, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05554.rows), (11628, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05555.rows), (11676, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05556.rows), (11713, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05557.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05546.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05547.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05548.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05549.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05550.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05551.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05552.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05553.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05554.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05555.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05556.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05557.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(11871, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05558.rows), (11873, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05559.rows), (11971, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05560.rows), (11973, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05561.rows), (11977, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05562.rows), (11978, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05563.rows), (11979, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05564.rows), (11985, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05565.rows), (12008, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05566.rows), (12019, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05567.rows), (12020, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05568.rows), (12021, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05569.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05558.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05559.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05560.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05561.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05562.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05563.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05564.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05565.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05566.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05567.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05568.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05569.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(12025, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05570.rows), (12028, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05571.rows), (12044, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05572.rows), (12045, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05573.rows), (12052, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05574.rows), (12053, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05575.rows), (12055, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05576.rows), (12070, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05577.rows), (12077, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05578.rows), (12088, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05579.rows), (12091, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05580.rows), (12096, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05581.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05570.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05571.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05572.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05573.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05574.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05575.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05576.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05577.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05578.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05579.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05580.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05581.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(12102, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05582.rows), (12124, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05583.rows), (12126, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05584.rows), (12135, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05585.rows), (12189, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05586.rows), (12273, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05587.rows), (12310, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05588.rows), (12319, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05589.rows), (12349, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05590.rows), (12374, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05591.rows), (12378, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05592.rows), (12399, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05593.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05582.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05583.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05584.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05585.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05586.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05587.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05588.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05589.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05590.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05591.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05592.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05593.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(12401, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05594.rows), (12417, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05595.rows), (12421, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05596.rows), (12423, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05597.rows), (12554, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05598.rows), (12684, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05599.rows), (12704, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05600.rows), (13499, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05601.rows), (13502, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05602.rows), (13639, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05603.rows), (17195, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05604.rows), (17226, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05605.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05594.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05595.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05596.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05597.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05598.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05599.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05600.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05601.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05602.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05603.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05604.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05605.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(17812, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05606.rows), (17845, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05607.rows), (17853, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05608.rows), (17856, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05609.rows), (17867, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05610.rows), (17868, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05611.rows), (17881, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05612.rows), (18077, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05613.rows), (1279, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05614.rows), (1721, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05615.rows), (18692, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05616.rows), (8125, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05617.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05606.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05607.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05608.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05609.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05610.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05611.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05612.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05613.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05614.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05615.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05616.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05617.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(15619, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05618.rows), (16569, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05619.rows), (9329, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05620.rows), (10204, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05621.rows), (14834, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05622.rows), (15083, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05623.rows), (15347, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05624.rows), (18537, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05625.rows), (18647, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05626.rows), (8844, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05627.rows), (8899, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05628.rows), (16381, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05629.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05618.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05619.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05620.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05621.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05622.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05623.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05624.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05625.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05626.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05627.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05628.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05629.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(18871, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05630.rows), (8124, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05631.rows), (8836, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05632.rows), (14715, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05633.rows), (15569, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05634.rows), (15659, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05635.rows), (15717, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05636.rows), (16531, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05637.rows), (17675, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05638.rows), (15616, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05639.rows), (16852, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05640.rows), (17677, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05641.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05630.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05631.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05632.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05633.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05634.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05635.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05636.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05637.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05638.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05639.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05640.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05641.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(18114, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05642.rows), (2767, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05643.rows), (2803, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05644.rows), (2829, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05645.rows), (2849, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05646.rows), (2969, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05647.rows), (2998, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05648.rows), (3107, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05649.rows), (3261, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05650.rows), (3264, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05651.rows), (3293, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05652.rows), (3463, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05653.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05642.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05643.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05644.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05645.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05646.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05647.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05648.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05649.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05650.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05651.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05652.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05653.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(3860, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05654.rows), (4325, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05655.rows), (4333, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05656.rows), (4348, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05657.rows), (4925, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05658.rows), (5046, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05659.rows), (5698, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05660.rows), (5763, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05661.rows), (6421, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05662.rows), (6626, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05663.rows), (6645, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05664.rows), (6872, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05665.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05654.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05655.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05656.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05657.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05658.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05659.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05660.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05661.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05662.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05663.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05664.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05665.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(7105, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05666.rows), (7121, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05667.rows), (7125, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05668.rows), (7134, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05669.rows), (7340, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05670.rows), (7399, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05671.rows), (7400, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05672.rows), (7409, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05673.rows), (7509, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05674.rows), (7524, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05675.rows), (7661, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05676.rows), (7666, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05677.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05666.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05667.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05668.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05669.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05670.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05671.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05672.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05673.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05674.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05675.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05676.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05677.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(7837, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05678.rows), (7840, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05679.rows), (7850, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05680.rows), (7957, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05681.rows), (7965, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05682.rows), (7982, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05683.rows), (8106, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05684.rows), (8108, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05685.rows), (8123, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05686.rows), (8690, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05687.rows), (8695, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05688.rows), (8769, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05689.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05678.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05679.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05680.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05681.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05682.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05683.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05684.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05685.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05686.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05687.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05688.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05689.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(8835, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05690.rows), (8849, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05691.rows), (8850, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05692.rows), (8853, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05693.rows), (8856, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05694.rows), (8867, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05695.rows), (8875, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05696.rows), (8884, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05697.rows), (8885, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05698.rows), (8897, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05699.rows), (8926, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05700.rows), (8937, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05701.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05690.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05691.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05692.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05693.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05694.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05695.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05696.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05697.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05698.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05699.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05700.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05701.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(8963, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05702.rows), (9014, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05703.rows), (9400, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05704.rows), (10190, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05705.rows), (10912, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05706.rows), (11033, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05707.rows), (12128, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05708.rows), (12222, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05709.rows), (12314, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05710.rows), (12337, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05711.rows), (12379, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05712.rows), (12420, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05713.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05702.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05703.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05704.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05705.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05706.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05707.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05708.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05709.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05710.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05711.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05712.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05713.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(12496, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05714.rows), (12501, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05715.rows), (14083, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05716.rows), (14137, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05717.rows), (14148, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05718.rows), (14178, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05719.rows), (14278, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05720.rows), (14476, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05721.rows), (14482, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05722.rows), (14523, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05723.rows), (14547, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05724.rows), (14557, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05725.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05714.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05715.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05716.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05717.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05718.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05719.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05720.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05721.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05722.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05723.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05724.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05725.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(14583, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05726.rows), (14620, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05727.rows), (14622, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05728.rows), (14625, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05729.rows), (14635, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05730.rows), (14693, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05731.rows), (14743, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05732.rows), (14788, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05733.rows), (14823, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05734.rows), (14938, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05735.rows), (14986, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05736.rows), (15040, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05737.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05726.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05727.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05728.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05729.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05730.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05731.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05732.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05733.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05734.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05735.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05736.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05737.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(15218, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05738.rows), (15227, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05739.rows), (15272, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05740.rows), (15301, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05741.rows), (15438, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05742.rows), (15444, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05743.rows), (15452, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05744.rows), (15463, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05745.rows), (15560, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05746.rows), (15591, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05747.rows), (15638, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05748.rows), (15684, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05749.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05738.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05739.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05740.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05741.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05742.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05743.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05744.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05745.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05746.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05747.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05748.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05749.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(15737, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05750.rows), (15769, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05751.rows), (15787, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05752.rows), (15824, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05753.rows), (15830, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05754.rows), (15845, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05755.rows), (16111, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05756.rows), (16172, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05757.rows), (16204, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05758.rows), (16208, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05759.rows), (16216, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05760.rows), (16238, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05761.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05750.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05751.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05752.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05753.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05754.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05755.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05756.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05757.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05758.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05759.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05760.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05761.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(16299, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05762.rows), (16506, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05763.rows), (16524, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05764.rows), (16536, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05765.rows), (16548, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05766.rows), (16629, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05767.rows), (16631, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05768.rows), (16657, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05769.rows), (16670, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05770.rows), (16723, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05771.rows), (16770, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05772.rows), (16807, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05773.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05762.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05763.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05764.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05765.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05766.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05767.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05768.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05769.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05770.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05771.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05772.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05773.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(16816, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05774.rows), (17098, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05775.rows), (17105, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05776.rows), (17261, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05777.rows), (17761, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05778.rows), (17893, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05779.rows), (18320, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05780.rows), (18330, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05781.rows), (18335, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05782.rows), (18338, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05783.rows), (18570, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05784.rows), (18750, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05785.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05774.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05775.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05776.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05777.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05778.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05779.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05780.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05781.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05782.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05783.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05784.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05785.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(18765, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05786.rows), (18766, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05787.rows), (18826, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05788.rows), (18955, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05789.rows), (999, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05790.rows), (1260, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05791.rows), (1666, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05792.rows), (1570, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05793.rows), (1638, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05794.rows), (1651, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05795.rows), (1685, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05796.rows), (16071, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05797.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05786.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05787.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05788.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05789.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05790.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05791.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05792.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05793.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05794.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05795.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05796.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05797.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(8928, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05798.rows), (17110, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05799.rows), (14626, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05800.rows), (14279, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05801.rows), (14694, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05802.rows), (18428, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05803.rows), (14090, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05804.rows), (14094, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05805.rows), (14524, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05806.rows), (14584, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05807.rows), (14845, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05808.rows), (15123, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05809.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05798.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05799.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05800.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05801.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05802.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05803.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05804.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05805.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05806.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05807.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05808.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05809.first_cover

end Group038

namespace Group039

def models : List (Nat × Rows) := [(15234, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05810.rows), (15442, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05811.rows), (15840, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05812.rows), (16551, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05813.rows), (16640, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05814.rows), (16750, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05815.rows), (16826, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05816.rows), (16842, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05817.rows), (17760, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05818.rows), (18760, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05819.rows), (2598, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05820.rows), (2606, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05821.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05810.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05811.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05812.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05813.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05814.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05815.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05816.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05817.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05818.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05819.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05820.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05821.first_cover

end Group039

namespace Group040

def models : List (Nat × Rows) := [(2759, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05822.rows), (2793, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05823.rows), (2800, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05824.rows), (2838, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05825.rows), (2848, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05826.rows), (2877, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05827.rows), (2878, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05828.rows), (2966, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05829.rows), (2967, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05830.rows), (2968, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05831.rows), (2970, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05832.rows), (2971, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05833.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05822.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05823.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05824.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05825.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05826.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05827.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05828.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05829.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05830.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05831.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05832.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05833.first_cover

end Group040

namespace Group041

def models : List (Nat × Rows) := [(2977, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05834.rows), (2978, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05835.rows), (2979, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05836.rows), (2981, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05837.rows), (2982, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05838.rows), (2983, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05839.rows), (2984, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05840.rows), (2992, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05841.rows), (2993, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05842.rows), (2995, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05843.rows), (2996, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05844.rows), (2999, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05845.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05834.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05835.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05836.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05837.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05838.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05839.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05840.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05841.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05842.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05843.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05844.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05845.first_cover

end Group041

namespace Group042

def models : List (Nat × Rows) := [(3088, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05846.rows), (3089, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05847.rows), (3090, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05848.rows), (3092, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05849.rows), (3093, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05850.rows), (3094, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05851.rows), (3095, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05852.rows), (3103, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05853.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05846.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05847.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05848.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05849.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05850.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05851.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05852.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart05853.first_cover

end Group042

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models)))) ++ (((Group010.models ++ Group011.models) ++ (Group012.models ++ (Group013.models ++ Group014.models))) ++ ((Group015.models ++ (Group016.models ++ Group017.models)) ++ (Group018.models ++ (Group019.models ++ Group020.models))))) ++ ((((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models))) ++ ((Group026.models ++ (Group027.models ++ Group028.models)) ++ (Group029.models ++ (Group030.models ++ Group031.models)))) ++ (((Group032.models ++ Group033.models) ++ (Group034.models ++ (Group035.models ++ Group036.models))) ++ ((Group037.models ++ (Group038.models ++ Group039.models)) ++ (Group040.models ++ (Group041.models ++ Group042.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions (DispositionBank.append Group013.dispositions Group014.dispositions))) (DispositionBank.append (DispositionBank.append Group015.dispositions (DispositionBank.append Group016.dispositions Group017.dispositions)) (DispositionBank.append Group018.dispositions (DispositionBank.append Group019.dispositions Group020.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions))) (DispositionBank.append (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)) (DispositionBank.append Group029.dispositions (DispositionBank.append Group030.dispositions Group031.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group032.dispositions Group033.dispositions) (DispositionBank.append Group034.dispositions (DispositionBank.append Group035.dispositions Group036.dispositions))) (DispositionBank.append (DispositionBank.append Group037.dispositions (DispositionBank.append Group038.dispositions Group039.dispositions)) (DispositionBank.append Group040.dispositions (DispositionBank.append Group041.dispositions Group042.dispositions))))))

theorem count : models.length = 512 := rfl

#print axioms complete
#print axioms count
end RankedCover05342To05854

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
