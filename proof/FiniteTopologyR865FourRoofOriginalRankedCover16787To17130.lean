module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16787To16799
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16799To16811
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16811To16823
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16823To16835
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16835To16847
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16847To16859
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16859To16871
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16871To16883
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16883To16895
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16895To16907
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16907To16919
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16919To16931
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16931To16943
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16943To16955
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16955To16967
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16967To16979
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16979To16991
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt16991To17003
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17003To17015
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17015To17027
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17027To17039
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17039To17051
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17051To17063
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17063To17075
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17075To17087
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17087To17099
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17099To17111
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17111To17123
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17123To17130

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover16787To17130

namespace Group000

def models : List (Nat × Rows) := [(16935, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16787.rows), (9150, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16788.rows), (2620, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16789.rows), (10234, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16790.rows), (16422, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16791.rows), (17746, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16792.rows), (8950, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16793.rows), (18177, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16794.rows), (18179, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16795.rows), (10526, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16796.rows), (14059, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16797.rows), (14066, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16798.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16787.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16788.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16789.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16790.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16791.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16792.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16793.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16794.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16795.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16796.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16797.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16798.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(16725, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16799.rows), (5537, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16800.rows), (14500, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16801.rows), (10118, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16802.rows), (9864, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16803.rows), (9983, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16804.rows), (15806, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16805.rows), (13456, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16806.rows), (14939, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16807.rows), (13248, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16808.rows), (9048, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16809.rows), (9221, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16810.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16799.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16800.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16801.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16802.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16803.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16804.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16805.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16806.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16807.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16808.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16809.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16810.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(7143, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16811.rows), (8163, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16812.rows), (10269, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16813.rows), (13074, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16814.rows), (13082, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16815.rows), (15563, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16816.rows), (15767, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16817.rows), (15825, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16818.rows), (16647, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16819.rows), (17068, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16820.rows), (17084, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16821.rows), (18753, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16822.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16811.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16812.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16813.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16814.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16815.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16816.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16817.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16818.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16819.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16820.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16821.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16822.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(10742, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16823.rows), (14638, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16824.rows), (14727, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16825.rows), (15732, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16826.rows), (18260, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16827.rows), (18418, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16828.rows), (14055, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16829.rows), (14065, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16830.rows), (16170, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16831.rows), (17628, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16832.rows), (17667, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16833.rows), (14406, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16834.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16823.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16824.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16825.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16826.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16827.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16828.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16829.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16830.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16831.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16832.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16833.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16834.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(16240, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16835.rows), (18910, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16836.rows), (15805, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16837.rows), (15882, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16838.rows), (16537, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16839.rows), (16680, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16840.rows), (16734, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16841.rows), (17402, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16842.rows), (16554, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16843.rows), (6452, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16844.rows), (15307, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16845.rows), (14531, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16846.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16835.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16836.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16837.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16838.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16839.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16840.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16841.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16842.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16843.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16844.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16845.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16846.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(15907, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16847.rows), (18794, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16848.rows), (16152, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16849.rows), (14774, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16850.rows), (17471, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16851.rows), (17574, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16852.rows), (18601, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16853.rows), (7734, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16854.rows), (16100, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16855.rows), (18163, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16856.rows), (18619, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16857.rows), (17700, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16858.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16847.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16848.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16849.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16850.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16851.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16852.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16853.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16854.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16855.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16856.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16857.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16858.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(18203, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16859.rows), (16281, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16860.rows), (14871, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16861.rows), (10249, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16862.rows), (14683, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16863.rows), (14702, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16864.rows), (9230, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16865.rows), (17721, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16866.rows), (17459, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16867.rows), (14477, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16868.rows), (14838, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16869.rows), (15778, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16870.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16859.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16860.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16861.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16862.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16863.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16864.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16865.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16866.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16867.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16868.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16869.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16870.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(15851, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16871.rows), (18793, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16872.rows), (15620, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16873.rows), (15768, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16874.rows), (15827, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16875.rows), (16621, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16876.rows), (17762, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16877.rows), (14707, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16878.rows), (10868, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16879.rows), (11013, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16880.rows), (18286, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16881.rows), (18311, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16882.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16871.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16872.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16873.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16874.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16875.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16876.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16877.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16878.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16879.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16880.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16881.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16882.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(15146, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16883.rows), (10870, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16884.rows), (18408, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16885.rows), (13315, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16886.rows), (10232, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16887.rows), (14322, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16888.rows), (18191, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16889.rows), (9212, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16890.rows), (15608, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16891.rows), (14110, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16892.rows), (10516, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16893.rows), (18183, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16894.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16883.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16884.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16885.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16886.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16887.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16888.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16889.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16890.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16891.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16892.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16893.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16894.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(18184, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16895.rows), (18161, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16896.rows), (13121, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16897.rows), (13135, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16898.rows), (15564, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16899.rows), (14679, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16900.rows), (15247, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16901.rows), (15451, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16902.rows), (15462, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16903.rows), (18807, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16904.rows), (11852, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16905.rows), (14091, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16906.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16895.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16896.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16897.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16898.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16899.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16900.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16901.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16902.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16903.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16904.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16905.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16906.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(14109, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16907.rows), (18490, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16908.rows), (16353, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16909.rows), (18756, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16910.rows), (14485, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16911.rows), (16384, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16912.rows), (17288, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16913.rows), (17342, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16914.rows), (10228, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16915.rows), (14212, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16916.rows), (15974, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16917.rows), (17586, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16918.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16907.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16908.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16909.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16910.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16911.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16912.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16913.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16914.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16915.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16916.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16917.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16918.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(18416, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16919.rows), (15235, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16920.rows), (15243, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16921.rows), (15259, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16922.rows), (15308, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16923.rows), (15335, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16924.rows), (16197, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16925.rows), (8997, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16926.rows), (17283, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16927.rows), (10898, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16928.rows), (16078, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16929.rows), (17578, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16930.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16919.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16920.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16921.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16922.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16923.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16924.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16925.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16926.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16927.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16928.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16929.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16930.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(12674, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16931.rows), (18636, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16932.rows), (18352, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16933.rows), (14605, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16934.rows), (16651, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16935.rows), (17686, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16936.rows), (18617, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16937.rows), (16760, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16938.rows), (16956, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16939.rows), (10293, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16940.rows), (10768, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16941.rows), (14733, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16942.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16931.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16932.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16933.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16934.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16935.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16936.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16937.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16938.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16939.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16940.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16941.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16942.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(17687, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16943.rows), (13533, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16944.rows), (18479, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16945.rows), (17630, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16946.rows), (17479, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16947.rows), (15096, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16948.rows), (15113, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16949.rows), (13450, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16950.rows), (15106, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16951.rows), (15141, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16952.rows), (13153, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16953.rows), (16300, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16954.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16943.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16944.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16945.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16946.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16947.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16948.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16949.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16950.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16951.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16952.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16953.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16954.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(14840, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16955.rows), (13407, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16956.rows), (10285, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16957.rows), (12939, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16958.rows), (17478, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16959.rows), (16335, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16960.rows), (17296, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16961.rows), (17580, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16962.rows), (18246, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16963.rows), (2644, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16964.rows), (10149, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16965.rows), (10113, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16966.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16955.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16956.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16957.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16958.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16959.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16960.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16961.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16962.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16963.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16964.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16965.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16966.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(13627, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16967.rows), (7570, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16968.rows), (9044, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16969.rows), (14618, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16970.rows), (15037, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16971.rows), (15034, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16972.rows), (14612, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16973.rows), (16728, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16974.rows), (15465, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16975.rows), (16179, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16976.rows), (16690, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16977.rows), (18529, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16978.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16967.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16968.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16969.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16970.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16971.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16972.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16973.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16974.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16975.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16976.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16977.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16978.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(17725, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16979.rows), (9993, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16980.rows), (8156, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16981.rows), (15251, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16982.rows), (11209, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16983.rows), (11361, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16984.rows), (11399, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16985.rows), (16006, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16986.rows), (16583, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16987.rows), (11049, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16988.rows), (14754, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16989.rows), (18357, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16990.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16979.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16980.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16981.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16982.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16983.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16984.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16985.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16986.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16987.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16988.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16989.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16990.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(13725, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16991.rows), (18566, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16992.rows), (15208, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16993.rows), (9480, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16994.rows), (15870, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16995.rows), (13271, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16996.rows), (13277, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16997.rows), (15922, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16998.rows), (16781, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16999.rows), (15592, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17000.rows), (17095, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17001.rows), (17796, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17002.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16991.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16992.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16993.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16994.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16995.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16996.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16997.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16998.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart16999.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17000.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17001.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17002.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(18326, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17003.rows), (15091, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17004.rows), (17641, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17005.rows), (18510, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17006.rows), (9381, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17007.rows), (14745, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17008.rows), (15793, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17009.rows), (14108, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17010.rows), (8972, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17011.rows), (16697, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17012.rows), (17719, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17013.rows), (17923, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17014.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17003.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17004.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17005.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17006.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17007.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17008.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17009.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17010.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17011.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17012.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17013.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17014.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(17928, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17015.rows), (10540, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17016.rows), (14592, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17017.rows), (16884, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17018.rows), (17684, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17019.rows), (16247, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17020.rows), (9966, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17021.rows), (14925, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17022.rows), (15105, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17023.rows), (18702, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17024.rows), (15330, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17025.rows), (17743, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17026.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17015.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17016.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17017.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17018.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17019.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17020.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17021.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17022.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17023.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17024.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17025.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17026.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(15570, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17027.rows), (18398, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17028.rows), (15309, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17029.rows), (15346, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17030.rows), (16280, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17031.rows), (15112, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17032.rows), (15312, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17033.rows), (16165, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17034.rows), (9157, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17035.rows), (10366, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17036.rows), (15200, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17037.rows), (13026, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17038.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17027.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17028.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17029.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17030.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17031.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17032.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17033.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17034.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17035.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17036.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17037.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17038.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(15302, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17039.rows), (11179, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17040.rows), (11423, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17041.rows), (18349, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17042.rows), (9193, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17043.rows), (15603, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17044.rows), (10271, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17045.rows), (14921, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17046.rows), (14952, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17047.rows), (15324, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17048.rows), (16196, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17049.rows), (16794, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17050.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17039.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17040.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17041.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17042.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17043.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17044.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17045.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17046.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17047.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17048.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17049.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17050.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(15277, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17051.rows), (16225, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17052.rows), (16237, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17053.rows), (8941, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17054.rows), (10440, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17055.rows), (10599, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17056.rows), (11094, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17057.rows), (11164, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17058.rows), (11261, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17059.rows), (11322, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17060.rows), (11397, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17061.rows), (14759, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17062.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17051.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17052.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17053.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17054.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17055.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17056.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17057.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17058.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17059.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17060.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17061.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17062.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(11081, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17063.rows), (11161, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17064.rows), (11248, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17065.rows), (11319, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17066.rows), (11392, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17067.rows), (14282, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17068.rows), (14724, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17069.rows), (15876, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17070.rows), (16649, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17071.rows), (14537, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17072.rows), (17770, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17073.rows), (16683, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17074.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17063.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17064.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17065.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17066.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17067.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17068.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17069.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17070.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17071.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17072.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17073.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17074.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(16740, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17075.rows), (16783, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17076.rows), (10330, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17077.rows), (18411, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17078.rows), (17500, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17079.rows), (16211, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17080.rows), (16018, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17081.rows), (17325, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17082.rows), (10383, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17083.rows), (15434, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17084.rows), (16223, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17085.rows), (16236, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17086.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17075.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17076.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17077.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17078.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17079.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17080.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17081.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17082.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17083.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17084.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17085.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17086.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(15404, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17087.rows), (16080, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17088.rows), (16217, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17089.rows), (16958, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17090.rows), (18573, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17091.rows), (7288, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17092.rows), (7568, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17093.rows), (14408, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17094.rows), (9094, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17095.rows), (10223, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17096.rows), (16007, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17097.rows), (17274, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17098.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17087.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17088.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17089.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17090.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17091.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17092.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17093.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17094.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17095.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17096.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17097.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17098.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(18327, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17099.rows), (11241, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17100.rows), (16187, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17101.rows), (11314, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17102.rows), (8905, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17103.rows), (14572, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17104.rows), (17540, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17105.rows), (14526, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17106.rows), (14648, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17107.rows), (14791, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17108.rows), (14971, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17109.rows), (15627, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17110.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17099.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17100.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17101.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17102.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17103.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17104.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17105.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17106.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17107.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17108.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17109.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17110.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(15641, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17111.rows), (15740, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17112.rows), (16573, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17113.rows), (16593, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17114.rows), (16635, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17115.rows), (18419, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17116.rows), (18552, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17117.rows), (14063, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17118.rows), (17468, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17119.rows), (17608, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17120.rows), (17676, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17121.rows), (17803, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17122.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17111.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17112.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17113.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17114.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17115.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17116.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17117.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17118.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17119.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17120.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17121.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17122.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(11316, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17123.rows), (15086, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17124.rows), (15593, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17125.rows), (13458, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17126.rows), (9248, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17127.rows), (15084, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17128.rows), (17486, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17129.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17123.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17124.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17125.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17126.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17127.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17128.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17129.first_cover

end Group028

def models : List (Nat × Rows) := ((((Group000.models ++ (Group001.models ++ Group002.models)) ++ ((Group003.models ++ Group004.models) ++ (Group005.models ++ Group006.models))) ++ ((Group007.models ++ (Group008.models ++ Group009.models)) ++ ((Group010.models ++ Group011.models) ++ (Group012.models ++ Group013.models)))) ++ (((Group014.models ++ (Group015.models ++ Group016.models)) ++ ((Group017.models ++ Group018.models) ++ (Group019.models ++ Group020.models))) ++ (((Group021.models ++ Group022.models) ++ (Group023.models ++ Group024.models)) ++ ((Group025.models ++ Group026.models) ++ (Group027.models ++ Group028.models)))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions (DispositionBank.append Group001.dispositions Group002.dispositions)) (DispositionBank.append (DispositionBank.append Group003.dispositions Group004.dispositions) (DispositionBank.append Group005.dispositions Group006.dispositions))) (DispositionBank.append (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)) (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions Group013.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group014.dispositions (DispositionBank.append Group015.dispositions Group016.dispositions)) (DispositionBank.append (DispositionBank.append Group017.dispositions Group018.dispositions) (DispositionBank.append Group019.dispositions Group020.dispositions))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions Group024.dispositions)) (DispositionBank.append (DispositionBank.append Group025.dispositions Group026.dispositions) (DispositionBank.append Group027.dispositions Group028.dispositions)))))

theorem count : models.length = 343 := rfl

#print axioms complete
#print axioms count
end RankedCover16787To17130

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
