module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16275To16287
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16287To16299
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16299To16311
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16311To16323
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16323To16335
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16335To16347
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16347To16359
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16359To16371
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16371To16383
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16383To16395
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16395To16407
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16407To16419
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16419To16431
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16431To16443
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16443To16455
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16455To16467
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16467To16479
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16479To16491
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16491To16503
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16503To16515
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16515To16527
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16527To16539
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16539To16551
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16551To16563
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16563To16575
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16575To16587
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16587To16599
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16599To16611
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16611To16623
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16623To16635
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16635To16647
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16647To16659
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16659To16671
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16671To16683
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16683To16695
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16695To16707
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16707To16719
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16719To16731
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16731To16743
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16743To16755
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16755To16767
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16767To16779
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16779To16787

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover16275To16787

namespace Group000

def models : List (Nat × Rows) := [(17116, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16275.rows), (15258, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16276.rows), (9190, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16277.rows), (9188, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16278.rows), (14367, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16279.rows), (13439, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16280.rows), (14578, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16281.rows), (14369, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16282.rows), (14685, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16283.rows), (14785, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16284.rows), (16134, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16285.rows), (16570, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16286.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16275.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16276.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16277.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16278.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16279.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16280.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16281.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16282.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16283.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16284.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16285.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16286.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(17528, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16287.rows), (7289, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16288.rows), (7737, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16289.rows), (17513, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16290.rows), (15290, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16291.rows), (16202, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16292.rows), (17247, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16293.rows), (11407, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16294.rows), (13163, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16295.rows), (17391, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16296.rows), (7569, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16297.rows), (8949, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16298.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16287.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16288.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16289.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16290.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16291.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16292.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16293.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16294.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16295.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16296.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16297.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16298.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(8999, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16299.rows), (9843, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16300.rows), (9846, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16301.rows), (9052, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16302.rows), (13299, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16303.rows), (15812, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16304.rows), (15898, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16305.rows), (9683, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16306.rows), (9962, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16307.rows), (8952, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16308.rows), (13130, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16309.rows), (10883, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16310.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16299.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16300.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16301.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16302.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16303.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16304.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16305.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16306.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16307.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16308.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16309.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16310.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(11250, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16311.rows), (13311, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16312.rows), (10184, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16313.rows), (10284, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16314.rows), (14668, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16315.rows), (18561, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16316.rows), (10162, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16317.rows), (10341, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16318.rows), (14711, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16319.rows), (15104, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16320.rows), (15786, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16321.rows), (17661, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16322.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16311.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16312.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16313.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16314.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16315.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16316.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16317.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16318.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16319.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16320.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16321.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16322.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(17694, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16323.rows), (8023, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16324.rows), (8041, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16325.rows), (13559, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16326.rows), (8058, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16327.rows), (14096, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16328.rows), (9181, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16329.rows), (9320, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16330.rows), (8598, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16331.rows), (14601, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16332.rows), (18572, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16333.rows), (15665, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16334.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16323.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16324.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16325.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16326.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16327.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16328.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16329.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16330.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16331.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16332.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16333.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16334.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(18715, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16335.rows), (8736, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16336.rows), (15027, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16337.rows), (16013, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16338.rows), (10467, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16339.rows), (15734, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16340.rows), (17631, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16341.rows), (6375, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16342.rows), (6388, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16343.rows), (13577, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16344.rows), (13209, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16345.rows), (17440, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16346.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16335.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16336.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16337.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16338.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16339.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16340.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16341.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16342.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16343.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16344.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16345.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16346.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(9350, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16347.rows), (6572, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16348.rows), (6573, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16349.rows), (14832, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16350.rows), (14536, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16351.rows), (16777, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16352.rows), (16088, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16353.rows), (17462, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16354.rows), (14105, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16355.rows), (13457, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16356.rows), (9768, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16357.rows), (9959, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16358.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16347.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16348.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16349.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16350.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16351.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16352.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16353.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16354.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16355.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16356.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16357.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16358.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(10482, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16359.rows), (10888, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16360.rows), (11257, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16361.rows), (14190, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16362.rows), (14068, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16363.rows), (13461, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16364.rows), (13143, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16365.rows), (9875, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16366.rows), (18791, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16367.rows), (8181, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16368.rows), (18492, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16369.rows), (13872, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16370.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16359.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16360.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16361.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16362.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16363.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16364.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16365.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16366.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16367.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16368.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16369.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16370.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(11954, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16371.rows), (13721, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16372.rows), (12861, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16373.rows), (12866, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16374.rows), (16239, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16375.rows), (12901, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16376.rows), (13040, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16377.rows), (15320, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16378.rows), (16966, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16379.rows), (17606, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16380.rows), (9336, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16381.rows), (17299, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16382.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16371.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16372.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16373.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16374.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16375.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16376.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16377.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16378.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16379.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16380.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16381.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16382.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(9825, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16383.rows), (12050, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16384.rows), (12075, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16385.rows), (12311, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16386.rows), (12395, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16387.rows), (14497, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16388.rows), (8993, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16389.rows), (9046, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16390.rows), (15050, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16391.rows), (17596, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16392.rows), (17720, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16393.rows), (15110, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16394.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16383.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16384.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16385.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16386.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16387.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16388.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16389.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16390.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16391.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16392.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16393.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16394.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(17597, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16395.rows), (15138, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16396.rows), (17581, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16397.rows), (9409, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16398.rows), (14539, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16399.rows), (9192, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16400.rows), (13092, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16401.rows), (15780, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16402.rows), (14579, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16403.rows), (14768, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16404.rows), (14782, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16405.rows), (14827, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16406.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16395.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16396.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16397.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16398.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16399.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16400.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16401.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16402.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16403.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16404.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16405.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16406.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(15132, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16407.rows), (15710, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16408.rows), (17718, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16409.rows), (14252, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16410.rows), (14289, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16411.rows), (14325, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16412.rows), (14350, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16413.rows), (14575, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16414.rows), (18443, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16415.rows), (8022, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16416.rows), (8042, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16417.rows), (6323, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16418.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16407.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16408.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16409.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16410.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16411.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16412.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16413.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16414.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16415.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16416.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16417.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16418.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(14412, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16419.rows), (13603, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16420.rows), (9880, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16421.rows), (9054, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16422.rows), (10328, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16423.rows), (14331, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16424.rows), (10778, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16425.rows), (14093, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16426.rows), (16755, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16427.rows), (18575, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16428.rows), (18441, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16429.rows), (14064, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16430.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16419.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16420.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16421.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16422.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16423.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16424.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16425.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16426.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16427.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16428.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16429.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16430.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(14056, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16431.rows), (14070, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16432.rows), (15612, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16433.rows), (10319, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16434.rows), (10747, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16435.rows), (9602, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16436.rows), (15077, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16437.rows), (18437, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16438.rows), (18448, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16439.rows), (13196, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16440.rows), (15147, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16441.rows), (16580, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16442.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16431.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16432.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16433.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16434.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16435.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16436.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16437.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16438.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16439.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16440.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16441.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16442.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(14756, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16443.rows), (15326, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16444.rows), (15349, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16445.rows), (16228, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16446.rows), (14061, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16447.rows), (14071, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16448.rows), (16230, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16449.rows), (18433, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16450.rows), (15268, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16451.rows), (13206, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16452.rows), (10449, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16453.rows), (16272, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16454.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16443.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16444.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16445.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16446.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16447.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16448.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16449.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16450.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16451.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16452.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16453.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16454.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(9691, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16455.rows), (8951, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16456.rows), (15334, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16457.rows), (18250, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16458.rows), (13228, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16459.rows), (17573, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16460.rows), (17595, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16461.rows), (14850, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16462.rows), (17331, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16463.rows), (8593, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16464.rows), (10250, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16465.rows), (8161, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16466.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16455.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16456.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16457.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16458.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16459.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16460.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16461.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16462.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16463.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16464.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16465.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16466.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(8735, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16467.rows), (14928, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16468.rows), (14933, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16469.rows), (15750, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16470.rows), (9738, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16471.rows), (15124, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16472.rows), (10237, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16473.rows), (15076, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16474.rows), (15102, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16475.rows), (15841, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16476.rows), (17536, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16477.rows), (17643, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16478.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16467.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16468.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16469.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16470.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16471.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16472.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16473.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16474.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16475.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16476.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16477.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16478.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(9677, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16479.rows), (9952, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16480.rows), (13222, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16481.rows), (14819, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16482.rows), (15074, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16483.rows), (15791, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16484.rows), (15914, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16485.rows), (15921, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16486.rows), (16052, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16487.rows), (16147, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16488.rows), (16459, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16489.rows), (16597, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16490.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16479.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16480.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16481.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16482.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16483.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16484.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16485.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16486.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16487.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16488.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16489.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16490.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(17361, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16491.rows), (14323, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16492.rows), (14809, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16493.rows), (14854, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16494.rows), (16764, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16495.rows), (17324, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16496.rows), (17521, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16497.rows), (17618, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16498.rows), (17658, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16499.rows), (18435, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16500.rows), (8017, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16501.rows), (8039, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16502.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16491.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16492.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16493.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16494.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16495.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16496.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16497.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16498.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16499.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16500.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16501.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16502.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(13727, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16503.rows), (14540, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16504.rows), (15131, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16505.rows), (15618, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16506.rows), (16510, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16507.rows), (17503, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16508.rows), (17635, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16509.rows), (8018, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16510.rows), (12660, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16511.rows), (12988, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16512.rows), (13636, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16513.rows), (14409, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16514.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16503.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16504.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16505.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16506.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16507.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16508.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16509.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16510.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16511.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16512.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16513.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16514.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(17545, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16515.rows), (18087, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16516.rows), (13827, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16517.rows), (13832, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16518.rows), (18047, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16519.rows), (18075, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16520.rows), (18086, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16521.rows), (11983, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16522.rows), (8165, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16523.rows), (16652, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16524.rows), (18232, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16525.rows), (14565, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16526.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16515.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16516.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16517.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16518.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16519.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16520.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16521.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16522.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16523.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16524.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16525.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16526.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(4929, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16527.rows), (18711, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16528.rows), (14826, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16529.rows), (15863, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16530.rows), (10226, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16531.rows), (16699, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16532.rows), (18696, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16533.rows), (10414, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16534.rows), (13195, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16535.rows), (16759, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16536.rows), (18444, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16537.rows), (15449, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16538.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16527.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16528.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16529.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16530.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16531.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16532.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16533.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16534.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16535.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16536.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16537.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16538.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(15479, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16539.rows), (17752, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16540.rows), (17753, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16541.rows), (14931, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16542.rows), (16766, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16543.rows), (14922, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16544.rows), (14081, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16545.rows), (14092, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16546.rows), (14603, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16547.rows), (8336, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16548.rows), (9304, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16549.rows), (15662, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16550.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16539.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16540.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16541.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16542.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16543.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16544.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16545.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16546.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16547.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16548.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16549.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16550.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(16654, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16551.rows), (10582, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16552.rows), (11990, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16553.rows), (12100, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16554.rows), (13910, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16555.rows), (10235, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16556.rows), (10320, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16557.rows), (16543, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16558.rows), (10461, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16559.rows), (10671, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16560.rows), (10748, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16561.rows), (17395, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16562.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16551.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16552.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16553.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16554.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16555.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16556.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16557.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16558.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16559.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16560.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16561.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16562.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(17413, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16563.rows), (13192, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16564.rows), (13822, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16565.rows), (18293, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16566.rows), (13084, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16567.rows), (18294, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16568.rows), (13246, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16569.rows), (9488, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16570.rows), (10309, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16571.rows), (16056, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16572.rows), (16301, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16573.rows), (11076, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16574.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16563.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16564.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16565.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16566.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16567.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16568.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16569.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16570.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16571.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16572.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16573.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16574.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(17345, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16575.rows), (8932, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16576.rows), (9191, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16577.rows), (10350, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16578.rows), (13238, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16579.rows), (17275, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16580.rows), (10889, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16581.rows), (11091, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16582.rows), (11258, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16583.rows), (10299, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16584.rows), (14798, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16585.rows), (14857, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16586.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16575.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16576.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16577.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16578.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16579.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16580.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16581.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16582.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16583.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16584.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16585.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16586.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(15785, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16587.rows), (17456, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16588.rows), (17460, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16589.rows), (17633, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16590.rows), (10553, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16591.rows), (12473, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16592.rows), (16762, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16593.rows), (12213, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16594.rows), (9770, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16595.rows), (13459, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16596.rows), (18639, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16597.rows), (9990, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16598.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16587.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16588.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16589.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16590.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16591.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16592.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16593.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16594.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16595.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16596.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16597.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16598.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(13426, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16599.rows), (9050, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16600.rows), (11385, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16601.rows), (10343, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16602.rows), (10354, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16603.rows), (14643, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16604.rows), (14775, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16605.rows), (14851, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16606.rows), (15849, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16607.rows), (14709, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16608.rows), (17571, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16609.rows), (15615, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16610.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16599.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16600.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16601.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16602.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16603.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16604.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16605.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16606.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16607.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16608.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16609.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16610.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(17600, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16611.rows), (13155, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16612.rows), (15846, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16613.rows), (9341, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16614.rows), (18450, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16615.rows), (18172, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16616.rows), (18452, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16617.rows), (17646, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16618.rows), (18187, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16619.rows), (18206, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16620.rows), (18230, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16621.rows), (16571, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16622.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16611.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16612.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16613.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16614.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16615.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16616.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16617.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16618.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16619.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16620.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16621.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16622.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(13536, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16623.rows), (9314, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16624.rows), (14687, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16625.rows), (16068, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16626.rows), (10678, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16627.rows), (16419, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16628.rows), (16421, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16629.rows), (16402, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16630.rows), (16724, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16631.rows), (16189, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16632.rows), (9043, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16633.rows), (10412, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16634.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16623.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16624.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16625.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16626.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16627.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16628.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16629.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16630.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16631.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16632.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16633.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16634.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(14538, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16635.rows), (17747, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16636.rows), (9096, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16637.rows), (14784, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16638.rows), (14908, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16639.rows), (14914, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16640.rows), (17624, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16641.rows), (15299, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16642.rows), (15304, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16643.rows), (15376, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16644.rows), (16184, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16645.rows), (9210, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16646.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16635.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16636.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16637.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16638.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16639.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16640.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16641.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16642.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16643.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16644.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16645.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16646.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(15079, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16647.rows), (13144, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16648.rows), (13190, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16649.rows), (10515, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16650.rows), (10902, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16651.rows), (12840, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16652.rows), (15157, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16653.rows), (14930, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16654.rows), (15456, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16655.rows), (15295, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16656.rows), (15467, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16657.rows), (8851, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16658.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16647.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16648.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16649.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16650.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16651.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16652.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16653.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16654.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16655.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16656.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16657.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16658.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(10312, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16659.rows), (10327, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16660.rows), (13223, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16661.rows), (14611, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16662.rows), (15624, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16663.rows), (16082, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16664.rows), (16153, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16665.rows), (17673, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16666.rows), (17690, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16667.rows), (10589, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16668.rows), (15799, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16669.rows), (15831, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16670.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16659.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16660.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16661.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16662.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16663.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16664.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16665.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16666.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16667.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16668.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16669.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16670.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(14783, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16671.rows), (15797, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16672.rows), (15826, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16673.rows), (16101, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16674.rows), (16587, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16675.rows), (18508, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16676.rows), (18600, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16677.rows), (15983, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16678.rows), (16692, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16679.rows), (16753, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16680.rows), (17514, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16681.rows), (17565, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16682.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16671.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16672.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16673.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16674.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16675.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16676.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16677.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16678.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16679.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16680.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16681.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16682.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(13969, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16683.rows), (18489, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16684.rows), (9386, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16685.rows), (9741, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16686.rows), (9594, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16687.rows), (13229, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16688.rows), (15053, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16689.rows), (10537, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16690.rows), (13105, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16691.rows), (8982, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16692.rows), (13214, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16693.rows), (8954, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16694.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16683.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16684.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16685.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16686.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16687.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16688.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16689.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16690.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16691.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16692.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16693.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16694.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(13740, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16695.rows), (14755, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16696.rows), (16079, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16697.rows), (18522, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16698.rows), (14220, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16699.rows), (14293, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16700.rows), (17629, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16701.rows), (6394, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16702.rows), (2630, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16703.rows), (10188, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16704.rows), (9438, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16705.rows), (9435, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16706.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16695.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16696.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16697.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16698.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16699.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16700.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16701.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16702.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16703.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16704.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16705.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16706.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(15439, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16707.rows), (15453, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16708.rows), (10115, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16709.rows), (15195, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16710.rows), (15205, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16711.rows), (15230, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16712.rows), (15287, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16713.rows), (15366, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16714.rows), (15464, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16715.rows), (15743, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16716.rows), (16186, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16717.rows), (12144, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16718.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16707.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16708.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16709.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16710.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16711.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16712.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16713.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16714.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16715.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16716.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16717.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16718.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(12805, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16719.rows), (15189, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16720.rows), (15250, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16721.rows), (15318, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16722.rows), (16190, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16723.rows), (12230, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16724.rows), (9775, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16725.rows), (9876, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16726.rows), (9996, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16727.rows), (14344, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16728.rows), (10897, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16729.rows), (14347, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16730.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16719.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16720.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16721.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16722.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16723.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16724.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16725.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16726.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16727.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16728.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16729.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16730.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(16192, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16731.rows), (12264, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16732.rows), (8978, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16733.rows), (17703, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16734.rows), (15317, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16735.rows), (18931, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16736.rows), (10904, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16737.rows), (10899, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16738.rows), (14080, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16739.rows), (15095, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16740.rows), (15033, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16741.rows), (18930, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16742.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16731.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16732.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16733.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16734.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16735.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16736.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16737.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16738.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16739.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16740.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16741.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16742.first_cover

end Group038

namespace Group039

def models : List (Nat × Rows) := [(13093, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16743.rows), (13455, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16744.rows), (17327, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16745.rows), (15611, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16746.rows), (9059, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16747.rows), (17277, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16748.rows), (13140, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16749.rows), (11208, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16750.rows), (11360, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16751.rows), (14915, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16752.rows), (15461, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16753.rows), (17323, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16754.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16743.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16744.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16745.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16746.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16747.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16748.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16749.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16750.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16751.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16752.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16753.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16754.first_cover

end Group039

namespace Group040

def models : List (Nat × Rows) := [(17491, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16755.rows), (13548, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16756.rows), (17113, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16757.rows), (17457, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16758.rows), (15098, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16759.rows), (15145, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16760.rows), (18328, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16761.rows), (18541, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16762.rows), (17659, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16763.rows), (14104, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16764.rows), (17911, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16765.rows), (17599, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16766.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16755.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16756.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16757.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16758.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16759.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16760.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16761.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16762.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16763.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16764.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16765.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16766.first_cover

end Group040

namespace Group041

def models : List (Nat × Rows) := [(16334, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16767.rows), (16314, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16768.rows), (15733, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16769.rows), (15155, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16770.rows), (17543, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16771.rows), (13133, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16772.rows), (17341, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16773.rows), (15800, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16774.rows), (15856, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16775.rows), (18732, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16776.rows), (10089, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16777.rows), (18480, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16778.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16767.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16768.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16769.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16770.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16771.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16772.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16773.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16774.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16775.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16776.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16777.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16778.first_cover

end Group041

namespace Group042

def models : List (Nat × Rows) := [(13091, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16779.rows), (14757, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16780.rows), (15600, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16781.rows), (14444, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16782.rows), (15946, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16783.rows), (10793, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16784.rows), (16227, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16785.rows), (16243, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16786.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16779.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16780.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16781.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16782.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16783.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16784.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16785.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16786.first_cover

end Group042

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models)))) ++ (((Group010.models ++ Group011.models) ++ (Group012.models ++ (Group013.models ++ Group014.models))) ++ ((Group015.models ++ (Group016.models ++ Group017.models)) ++ (Group018.models ++ (Group019.models ++ Group020.models))))) ++ ((((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models))) ++ ((Group026.models ++ (Group027.models ++ Group028.models)) ++ (Group029.models ++ (Group030.models ++ Group031.models)))) ++ (((Group032.models ++ Group033.models) ++ (Group034.models ++ (Group035.models ++ Group036.models))) ++ ((Group037.models ++ (Group038.models ++ Group039.models)) ++ (Group040.models ++ (Group041.models ++ Group042.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions (DispositionBank.append Group013.dispositions Group014.dispositions))) (DispositionBank.append (DispositionBank.append Group015.dispositions (DispositionBank.append Group016.dispositions Group017.dispositions)) (DispositionBank.append Group018.dispositions (DispositionBank.append Group019.dispositions Group020.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions))) (DispositionBank.append (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)) (DispositionBank.append Group029.dispositions (DispositionBank.append Group030.dispositions Group031.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group032.dispositions Group033.dispositions) (DispositionBank.append Group034.dispositions (DispositionBank.append Group035.dispositions Group036.dispositions))) (DispositionBank.append (DispositionBank.append Group037.dispositions (DispositionBank.append Group038.dispositions Group039.dispositions)) (DispositionBank.append Group040.dispositions (DispositionBank.append Group041.dispositions Group042.dispositions))))))

theorem count : models.length = 512 := rfl

#print axioms complete
#print axioms count
end RankedCover16275To16787

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
