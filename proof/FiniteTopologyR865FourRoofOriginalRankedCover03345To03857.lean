module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03345To03357
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03357To03369
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03369To03381
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03381To03393
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03393To03405
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03405To03417
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03417To03429
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03429To03441
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03441To03453
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03453To03465
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03465To03477
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03477To03489
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03489To03501
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03501To03513
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03513To03525
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03525To03537
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03537To03549
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03549To03561
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03561To03573
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03573To03585
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03585To03597
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03597To03609
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03609To03621
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03621To03633
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03633To03645
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03645To03657
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03657To03669
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03669To03681
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03681To03693
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03693To03705
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03705To03717
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03717To03729
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03729To03741
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03741To03753
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03753To03765
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03765To03777
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03777To03789
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03789To03801
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03801To03813
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03813To03825
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03825To03837
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03837To03849
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt03849To03857

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover03345To03857

namespace Group000

def models : List (Nat × Rows) := [(2120, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03345.rows), (2126, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03346.rows), (2130, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03347.rows), (2134, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03348.rows), (2135, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03349.rows), (2150, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03350.rows), (2161, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03351.rows), (2165, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03352.rows), (2166, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03353.rows), (2173, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03354.rows), (2205, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03355.rows), (2210, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03356.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03345.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03346.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03347.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03348.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03349.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03350.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03351.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03352.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03353.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03354.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03355.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03356.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(2254, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03357.rows), (2257, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03358.rows), (2283, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03359.rows), (2313, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03360.rows), (2336, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03361.rows), (2342, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03362.rows), (2362, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03363.rows), (2373, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03364.rows), (2390, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03365.rows), (2393, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03366.rows), (2423, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03367.rows), (2424, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03368.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03357.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03358.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03359.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03360.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03361.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03362.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03363.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03364.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03365.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03366.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03367.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03368.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(2434, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03369.rows), (2478, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03370.rows), (2509, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03371.rows), (2520, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03372.rows), (2526, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03373.rows), (2530, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03374.rows), (2563, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03375.rows), (2571, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03376.rows), (2616, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03377.rows), (2618, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03378.rows), (2624, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03379.rows), (3011, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03380.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03369.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03370.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03371.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03372.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03373.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03374.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03375.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03376.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03377.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03378.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03379.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03380.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(3018, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03381.rows), (3027, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03382.rows), (3034, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03383.rows), (3148, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03384.rows), (3158, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03385.rows), (3160, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03386.rows), (4198, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03387.rows), (4259, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03388.rows), (4300, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03389.rows), (4766, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03390.rows), (4771, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03391.rows), (4884, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03392.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03381.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03382.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03383.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03384.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03385.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03386.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03387.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03388.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03389.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03390.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03391.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03392.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(5033, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03393.rows), (5162, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03394.rows), (5244, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03395.rows), (5484, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03396.rows), (5500, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03397.rows), (5532, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03398.rows), (5637, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03399.rows), (5648, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03400.rows), (5737, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03401.rows), (5969, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03402.rows), (6335, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03403.rows), (6377, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03404.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03393.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03394.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03395.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03396.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03397.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03398.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03399.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03400.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03401.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03402.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03403.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03404.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(6379, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03405.rows), (6387, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03406.rows), (6435, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03407.rows), (6439, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03408.rows), (6466, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03409.rows), (6477, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03410.rows), (6491, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03411.rows), (6506, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03412.rows), (6507, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03413.rows), (6527, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03414.rows), (6561, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03415.rows), (6571, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03416.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03405.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03406.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03407.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03408.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03409.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03410.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03411.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03412.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03413.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03414.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03415.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03416.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(6599, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03417.rows), (6601, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03418.rows), (7005, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03419.rows), (7142, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03420.rows), (7732, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03421.rows), (7733, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03422.rows), (7735, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03423.rows), (8027, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03424.rows), (8036, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03425.rows), (8063, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03426.rows), (8075, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03427.rows), (8087, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03428.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03417.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03418.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03419.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03420.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03421.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03422.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03423.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03424.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03425.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03426.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03427.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03428.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(8297, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03429.rows), (8300, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03430.rows), (8331, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03431.rows), (8383, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03432.rows), (8389, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03433.rows), (8510, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03434.rows), (8511, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03435.rows), (8513, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03436.rows), (8516, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03437.rows), (8596, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03438.rows), (8728, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03439.rows), (8998, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03440.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03429.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03430.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03431.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03432.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03433.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03434.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03435.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03436.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03437.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03438.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03439.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03440.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(9037, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03441.rows), (9074, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03442.rows), (9075, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03443.rows), (9079, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03444.rows), (9086, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03445.rows), (9090, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03446.rows), (9110, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03447.rows), (9112, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03448.rows), (9113, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03449.rows), (9115, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03450.rows), (9136, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03451.rows), (9137, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03452.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03441.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03442.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03443.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03444.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03445.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03446.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03447.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03448.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03449.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03450.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03451.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03452.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(9141, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03453.rows), (9293, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03454.rows), (9309, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03455.rows), (9326, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03456.rows), (9382, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03457.rows), (9596, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03458.rows), (9603, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03459.rows), (9604, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03460.rows), (9605, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03461.rows), (9607, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03462.rows), (9620, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03463.rows), (9624, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03464.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03453.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03454.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03455.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03456.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03457.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03458.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03459.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03460.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03461.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03462.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03463.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03464.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(9685, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03465.rows), (9687, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03466.rows), (9692, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03467.rows), (9736, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03468.rows), (9737, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03469.rows), (9756, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03470.rows), (9872, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03471.rows), (10286, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03472.rows), (10302, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03473.rows), (10339, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03474.rows), (10342, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03475.rows), (10364, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03476.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03465.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03466.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03467.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03468.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03469.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03470.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03471.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03472.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03473.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03474.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03475.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03476.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(10382, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03477.rows), (10539, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03478.rows), (10559, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03479.rows), (10560, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03480.rows), (10563, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03481.rows), (10579, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03482.rows), (10588, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03483.rows), (10663, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03484.rows), (10665, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03485.rows), (10670, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03486.rows), (10734, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03487.rows), (10737, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03488.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03477.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03478.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03479.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03480.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03481.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03482.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03483.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03484.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03485.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03486.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03487.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03488.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(10740, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03489.rows), (10753, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03490.rows), (10766, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03491.rows), (10863, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03492.rows), (10865, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03493.rows), (10867, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03494.rows), (10869, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03495.rows), (10872, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03496.rows), (10882, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03497.rows), (10956, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03498.rows), (10957, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03499.rows), (10969, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03500.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03489.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03490.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03491.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03492.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03493.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03494.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03495.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03496.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03497.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03498.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03499.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03500.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(11048, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03501.rows), (11141, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03502.rows), (11157, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03503.rows), (11177, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03504.rows), (11204, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03505.rows), (11217, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03506.rows), (11297, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03507.rows), (11303, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03508.rows), (11323, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03509.rows), (11332, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03510.rows), (11335, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03511.rows), (11348, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03512.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03501.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03502.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03503.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03504.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03505.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03506.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03507.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03508.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03509.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03510.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03511.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03512.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(11487, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03513.rows), (11509, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03514.rows), (11577, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03515.rows), (11613, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03516.rows), (11614, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03517.rows), (11651, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03518.rows), (11722, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03519.rows), (12679, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03520.rows), (12681, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03521.rows), (12703, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03522.rows), (12814, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03523.rows), (12816, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03524.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03513.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03514.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03515.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03516.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03517.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03518.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03519.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03520.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03521.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03522.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03523.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03524.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(12869, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03525.rows), (12940, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03526.rows), (13157, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03527.rows), (13161, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03528.rows), (13261, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03529.rows), (13296, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03530.rows), (13415, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03531.rows), (13428, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03532.rows), (13435, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03533.rows), (13558, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03534.rows), (13564, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03535.rows), (13568, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03536.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03525.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03526.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03527.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03528.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03529.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03530.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03531.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03532.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03533.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03534.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03535.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03536.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(13596, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03537.rows), (13650, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03538.rows), (13685, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03539.rows), (13718, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03540.rows), (13739, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03541.rows), (13775, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03542.rows), (13786, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03543.rows), (13841, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03544.rows), (14086, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03545.rows), (14185, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03546.rows), (14227, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03547.rows), (14228, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03548.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03537.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03538.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03539.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03540.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03541.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03542.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03543.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03544.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03545.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03546.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03547.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03548.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(14231, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03549.rows), (14245, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03550.rows), (14258, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03551.rows), (14306, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03552.rows), (14336, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03553.rows), (14343, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03554.rows), (14346, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03555.rows), (14561, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03556.rows), (14649, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03557.rows), (14663, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03558.rows), (14671, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03559.rows), (14682, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03560.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03549.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03550.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03551.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03552.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03553.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03554.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03555.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03556.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03557.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03558.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03559.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03560.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(14710, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03561.rows), (14795, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03562.rows), (14864, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03563.rows), (14892, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03564.rows), (14895, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03565.rows), (14906, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03566.rows), (14910, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03567.rows), (15024, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03568.rows), (15029, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03569.rows), (15070, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03570.rows), (15094, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03571.rows), (15101, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03572.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03561.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03562.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03563.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03564.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03565.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03566.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03567.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03568.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03569.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03570.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03571.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03572.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(15139, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03573.rows), (15152, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03574.rows), (15712, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03575.rows), (15731, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03576.rows), (15744, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03577.rows), (15796, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03578.rows), (15813, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03579.rows), (15817, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03580.rows), (15869, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03581.rows), (15901, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03582.rows), (15938, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03583.rows), (15940, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03584.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03573.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03574.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03575.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03576.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03577.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03578.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03579.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03580.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03581.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03582.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03583.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03584.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(15952, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03585.rows), (15954, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03586.rows), (15956, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03587.rows), (15975, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03588.rows), (16031, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03589.rows), (16032, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03590.rows), (16058, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03591.rows), (16060, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03592.rows), (16273, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03593.rows), (16415, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03594.rows), (16712, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03595.rows), (16778, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03596.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03585.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03586.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03587.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03588.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03589.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03590.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03591.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03592.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03593.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03594.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03595.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03596.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(16793, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03597.rows), (17147, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03598.rows), (17156, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03599.rows), (17167, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03600.rows), (17210, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03601.rows), (17212, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03602.rows), (17240, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03603.rows), (17430, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03604.rows), (17499, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03605.rows), (17502, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03606.rows), (17559, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03607.rows), (17566, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03608.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03597.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03598.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03599.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03600.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03601.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03602.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03603.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03604.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03605.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03606.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03607.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03608.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(17705, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03609.rows), (18145, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03610.rows), (18285, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03611.rows), (18287, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03612.rows), (18292, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03613.rows), (18297, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03614.rows), (18298, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03615.rows), (18301, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03616.rows), (18310, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03617.rows), (18609, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03618.rows), (18612, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03619.rows), (18615, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03620.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03609.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03610.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03611.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03612.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03613.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03614.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03615.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03616.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03617.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03618.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03619.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03620.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(18634, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03621.rows), (18709, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03622.rows), (6330, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03623.rows), (14420, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03624.rows), (6393, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03625.rows), (6540, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03626.rows), (7140, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03627.rows), (8033, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03628.rows), (8150, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03629.rows), (8394, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03630.rows), (8588, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03631.rows), (8990, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03632.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03621.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03622.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03623.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03624.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03625.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03626.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03627.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03628.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03629.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03630.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03631.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03632.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(9587, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03633.rows), (9694, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03634.rows), (9839, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03635.rows), (9858, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03636.rows), (12717, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03637.rows), (12778, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03638.rows), (13442, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03639.rows), (13666, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03640.rows), (13743, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03641.rows), (14058, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03642.rows), (14311, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03643.rows), (14318, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03644.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03633.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03634.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03635.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03636.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03637.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03638.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03639.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03640.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03641.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03642.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03643.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03644.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(15005, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03645.rows), (15025, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03646.rows), (15889, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03647.rows), (18147, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03648.rows), (18154, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03649.rows), (1158, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03650.rows), (1175, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03651.rows), (1213, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03652.rows), (1127, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03653.rows), (233, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03654.rows), (243, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03655.rows), (1789, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03656.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03645.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03646.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03647.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03648.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03649.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03650.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03651.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03652.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03653.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03654.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03655.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03656.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(1901, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03657.rows), (1939, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03658.rows), (2076, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03659.rows), (2097, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03660.rows), (2098, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03661.rows), (2141, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03662.rows), (2206, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03663.rows), (2235, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03664.rows), (3166, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03665.rows), (3180, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03666.rows), (3310, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03667.rows), (4241, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03668.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03657.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03658.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03659.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03660.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03661.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03662.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03663.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03664.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03665.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03666.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03667.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03668.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(4303, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03669.rows), (4486, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03670.rows), (4487, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03671.rows), (4509, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03672.rows), (4510, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03673.rows), (4973, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03674.rows), (4979, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03675.rows), (5163, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03676.rows), (5247, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03677.rows), (5294, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03678.rows), (5640, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03679.rows), (5952, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03680.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03669.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03670.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03671.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03672.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03673.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03674.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03675.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03676.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03677.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03678.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03679.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03680.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(5964, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03681.rows), (6052, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03682.rows), (6174, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03683.rows), (11576, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03684.rows), (11581, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03685.rows), (11705, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03686.rows), (11765, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03687.rows), (9247, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03688.rows), (9317, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03689.rows), (9331, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03690.rows), (8994, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03691.rows), (16064, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03692.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03681.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03682.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03683.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03684.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03685.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03686.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03687.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03688.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03689.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03690.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03691.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03692.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(9724, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03693.rows), (13179, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03694.rows), (15854, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03695.rows), (14416, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03696.rows), (2500, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03697.rows), (6319, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03698.rows), (6329, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03699.rows), (6453, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03700.rows), (6703, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03701.rows), (7139, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03702.rows), (7287, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03703.rows), (8088, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03704.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03693.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03694.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03695.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03696.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03697.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03698.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03699.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03700.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03701.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03702.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03703.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03704.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(8254, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03705.rows), (8262, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03706.rows), (8387, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03707.rows), (8393, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03708.rows), (8446, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03709.rows), (8450, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03710.rows), (8586, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03711.rows), (8944, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03712.rows), (8948, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03713.rows), (8995, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03714.rows), (8996, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03715.rows), (9005, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03716.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03705.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03706.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03707.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03708.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03709.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03710.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03711.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03712.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03713.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03714.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03715.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03716.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(9007, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03717.rows), (9040, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03718.rows), (9042, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03719.rows), (9051, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03720.rows), (9080, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03721.rows), (9092, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03722.rows), (9097, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03723.rows), (9114, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03724.rows), (9138, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03725.rows), (9165, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03726.rows), (9204, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03727.rows), (9206, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03728.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03717.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03718.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03719.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03720.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03721.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03722.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03723.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03724.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03725.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03726.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03727.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03728.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(9208, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03729.rows), (9209, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03730.rows), (9226, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03731.rows), (9246, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03732.rows), (9266, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03733.rows), (9279, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03734.rows), (9298, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03735.rows), (9300, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03736.rows), (9310, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03737.rows), (9340, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03738.rows), (9355, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03739.rows), (9368, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03740.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03729.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03730.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03731.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03732.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03733.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03734.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03735.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03736.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03737.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03738.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03739.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03740.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(9380, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03741.rows), (9383, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03742.rows), (9384, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03743.rows), (9492, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03744.rows), (9493, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03745.rows), (9494, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03746.rows), (9581, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03747.rows), (9582, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03748.rows), (9583, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03749.rows), (9589, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03750.rows), (9682, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03751.rows), (9734, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03752.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03741.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03742.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03743.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03744.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03745.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03746.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03747.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03748.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03749.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03750.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03751.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03752.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(9842, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03753.rows), (9847, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03754.rows), (10248, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03755.rows), (10274, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03756.rows), (10275, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03757.rows), (10283, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03758.rows), (10305, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03759.rows), (10337, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03760.rows), (10402, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03761.rows), (10508, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03762.rows), (10513, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03763.rows), (10562, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03764.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03753.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03754.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03755.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03756.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03757.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03758.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03759.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03760.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03761.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03762.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03763.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03764.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(10564, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03765.rows), (10565, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03766.rows), (10569, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03767.rows), (10598, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03768.rows), (10664, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03769.rows), (10666, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03770.rows), (10681, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03771.rows), (10960, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03772.rows), (10962, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03773.rows), (11012, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03774.rows), (11050, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03775.rows), (11073, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03776.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03765.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03766.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03767.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03768.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03769.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03770.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03771.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03772.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03773.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03774.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03775.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03776.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(11074, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03777.rows), (11160, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03778.rows), (11205, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03779.rows), (11237, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03780.rows), (11245, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03781.rows), (11247, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03782.rows), (11318, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03783.rows), (11321, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03784.rows), (12719, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03785.rows), (13108, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03786.rows), (13112, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03787.rows), (13119, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03788.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03777.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03778.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03779.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03780.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03781.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03782.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03783.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03784.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03785.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03786.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03787.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03788.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(13147, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03789.rows), (13149, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03790.rows), (13267, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03791.rows), (13272, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03792.rows), (13379, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03793.rows), (13550, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03794.rows), (13554, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03795.rows), (13563, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03796.rows), (13573, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03797.rows), (13590, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03798.rows), (13605, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03799.rows), (13647, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03800.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03789.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03790.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03791.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03792.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03793.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03794.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03795.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03796.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03797.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03798.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03799.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03800.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(13726, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03801.rows), (14054, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03802.rows), (14062, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03803.rows), (14085, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03804.rows), (14184, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03805.rows), (14234, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03806.rows), (14238, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03807.rows), (14255, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03808.rows), (14341, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03809.rows), (14723, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03810.rows), (14738, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03811.rows), (14793, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03812.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03801.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03802.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03803.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03804.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03805.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03806.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03807.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03808.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03809.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03810.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03811.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03812.first_cover

end Group038

namespace Group039

def models : List (Nat × Rows) := [(14794, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03813.rows), (14884, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03814.rows), (14899, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03815.rows), (14926, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03816.rows), (14959, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03817.rows), (14963, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03818.rows), (14969, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03819.rows), (14970, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03820.rows), (14974, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03821.rows), (14979, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03822.rows), (14983, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03823.rows), (14998, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03824.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03813.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03814.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03815.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03816.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03817.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03818.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03819.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03820.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03821.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03822.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03823.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03824.first_cover

end Group039

namespace Group040

def models : List (Nat × Rows) := [(15001, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03825.rows), (15010, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03826.rows), (15011, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03827.rows), (15019, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03828.rows), (15026, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03829.rows), (15032, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03830.rows), (15036, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03831.rows), (15048, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03832.rows), (15078, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03833.rows), (15111, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03834.rows), (15149, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03835.rows), (15626, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03836.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03825.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03826.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03827.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03828.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03829.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03830.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03831.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03832.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03833.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03834.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03835.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03836.first_cover

end Group040

namespace Group041

def models : List (Nat × Rows) := [(15704, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03837.rows), (15711, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03838.rows), (15713, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03839.rows), (15725, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03840.rows), (15729, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03841.rows), (15758, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03842.rows), (15776, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03843.rows), (15784, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03844.rows), (15900, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03845.rows), (15929, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03846.rows), (15939, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03847.rows), (15953, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03848.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03837.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03838.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03839.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03840.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03841.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03842.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03843.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03844.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03845.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03846.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03847.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03848.first_cover

end Group041

namespace Group042

def models : List (Nat × Rows) := [(15957, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03849.rows), (15960, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03850.rows), (15967, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03851.rows), (15972, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03852.rows), (16026, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03853.rows), (16034, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03854.rows), (16057, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03855.rows), (16345, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03856.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03849.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03850.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03851.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03852.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03853.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03854.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03855.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart03856.first_cover

end Group042

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models)))) ++ (((Group010.models ++ Group011.models) ++ (Group012.models ++ (Group013.models ++ Group014.models))) ++ ((Group015.models ++ (Group016.models ++ Group017.models)) ++ (Group018.models ++ (Group019.models ++ Group020.models))))) ++ ((((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models))) ++ ((Group026.models ++ (Group027.models ++ Group028.models)) ++ (Group029.models ++ (Group030.models ++ Group031.models)))) ++ (((Group032.models ++ Group033.models) ++ (Group034.models ++ (Group035.models ++ Group036.models))) ++ ((Group037.models ++ (Group038.models ++ Group039.models)) ++ (Group040.models ++ (Group041.models ++ Group042.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions (DispositionBank.append Group013.dispositions Group014.dispositions))) (DispositionBank.append (DispositionBank.append Group015.dispositions (DispositionBank.append Group016.dispositions Group017.dispositions)) (DispositionBank.append Group018.dispositions (DispositionBank.append Group019.dispositions Group020.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions))) (DispositionBank.append (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)) (DispositionBank.append Group029.dispositions (DispositionBank.append Group030.dispositions Group031.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group032.dispositions Group033.dispositions) (DispositionBank.append Group034.dispositions (DispositionBank.append Group035.dispositions Group036.dispositions))) (DispositionBank.append (DispositionBank.append Group037.dispositions (DispositionBank.append Group038.dispositions Group039.dispositions)) (DispositionBank.append Group040.dispositions (DispositionBank.append Group041.dispositions Group042.dispositions))))))

theorem count : models.length = 512 := rfl

#print axioms complete
#print axioms count
end RankedCover03345To03857

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
