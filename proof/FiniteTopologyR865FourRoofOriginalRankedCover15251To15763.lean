module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15251To15263
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15263To15275
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15275To15287
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15287To15299
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15299To15311
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15311To15323
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15323To15335
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15335To15347
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15347To15359
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15359To15371
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15371To15383
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15383To15395
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15395To15407
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15407To15419
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15419To15431
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15431To15443
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15443To15455
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15455To15467
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15467To15479
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15479To15491
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15491To15503
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15503To15515
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15515To15527
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15527To15539
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15539To15551
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15551To15563
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15563To15575
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15575To15587
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15587To15599
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15599To15611
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15611To15623
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15623To15635
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15635To15647
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15647To15659
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15659To15671
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15671To15683
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15683To15695
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15695To15707
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15707To15719
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15719To15731
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15731To15743
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15743To15755
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt15755To15763

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover15251To15763

namespace Group000

def models : List (Nat × Rows) := [(9333, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15251.rows), (15814, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15252.rows), (17255, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15253.rows), (7291, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15254.rows), (10287, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15255.rows), (10375, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15256.rows), (10391, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15257.rows), (10392, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15258.rows), (13113, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15259.rows), (13218, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15260.rows), (14856, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15261.rows), (16103, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15262.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15251.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15252.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15253.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15254.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15255.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15256.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15257.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15258.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15259.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15260.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15261.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15262.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(17254, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15263.rows), (18096, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15264.rows), (18106, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15265.rows), (7740, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15266.rows), (13908, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15267.rows), (18052, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15268.rows), (17343, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15269.rows), (8162, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15270.rows), (10542, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15271.rows), (15890, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15272.rows), (8164, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15273.rows), (13875, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15274.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15263.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15264.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15265.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15266.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15267.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15268.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15269.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15270.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15271.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15272.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15273.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15274.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(17515, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15275.rows), (9923, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15276.rows), (15964, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15277.rows), (9819, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15278.rows), (9145, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15279.rows), (5387, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15280.rows), (10914, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15281.rows), (17563, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15282.rows), (18539, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15283.rows), (5897, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15284.rows), (10011, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15285.rows), (15435, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15286.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15275.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15276.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15277.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15278.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15279.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15280.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15281.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15282.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15283.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15284.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15285.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15286.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(10549, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15287.rows), (15328, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15288.rows), (15348, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15289.rows), (15976, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15290.rows), (5260, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15291.rows), (5704, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15292.rows), (15450, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15293.rows), (17610, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15294.rows), (7075, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15295.rows), (6755, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15296.rows), (6830, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15297.rows), (12551, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15298.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15287.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15288.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15289.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15290.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15291.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15292.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15293.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15294.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15295.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15296.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15297.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15298.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(12582, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15299.rows), (9985, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15300.rows), (13282, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15301.rows), (9927, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15302.rows), (13817, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15303.rows), (17145, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15304.rows), (6411, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15305.rows), (6514, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15306.rows), (8060, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15307.rows), (13927, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15308.rows), (14012, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15309.rows), (9374, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15310.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15299.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15300.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15301.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15302.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15303.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15304.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15305.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15306.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15307.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15308.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15309.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15310.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(17974, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15311.rows), (17992, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15312.rows), (13266, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15313.rows), (4332, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15314.rows), (10473, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15315.rows), (7338, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15316.rows), (7495, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15317.rows), (7880, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15318.rows), (10426, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15319.rows), (17436, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15320.rows), (13472, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15321.rows), (9099, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15322.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15311.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15312.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15313.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15314.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15315.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15316.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15317.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15318.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15319.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15320.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15321.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15322.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(11430, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15323.rows), (17337, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15324.rows), (2510, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15325.rows), (17522, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15326.rows), (18410, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15327.rows), (8037, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15328.rows), (11435, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15329.rows), (12661, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15330.rows), (15656, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15331.rows), (11878, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15332.rows), (10720, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15333.rows), (12643, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15334.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15323.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15324.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15325.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15326.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15327.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15328.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15329.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15330.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15331.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15332.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15333.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15334.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(12046, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15335.rows), (9283, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15336.rows), (9179, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15337.rows), (9155, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15338.rows), (9439, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15339.rows), (13109, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15340.rows), (13132, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15341.rows), (13275, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15342.rows), (10233, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15343.rows), (13154, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15344.rows), (14815, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15345.rows), (18590, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15346.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15335.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15336.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15337.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15338.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15339.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15340.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15341.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15342.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15343.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15344.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15345.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15346.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(11405, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15347.rows), (13177, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15348.rows), (13231, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15349.rows), (14787, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15350.rows), (14811, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15351.rows), (17333, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15352.rows), (10772, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15353.rows), (14296, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15354.rows), (14353, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15355.rows), (17346, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15356.rows), (17390, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15357.rows), (6483, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15358.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15347.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15348.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15349.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15350.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15351.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15352.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15353.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15354.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15355.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15356.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15357.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15358.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(8044, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15359.rows), (8048, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15360.rows), (8076, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15361.rows), (8298, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15362.rows), (12824, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15363.rows), (12952, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15364.rows), (12997, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15365.rows), (13569, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15366.rows), (13574, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15367.rows), (15606, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15368.rows), (17533, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15369.rows), (6456, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15370.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15359.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15360.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15361.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15362.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15363.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15364.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15365.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15366.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15367.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15368.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15369.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15370.first_cover

end Group009

namespace Group010

def models : List (Nat × Rows) := [(11963, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15371.rows), (12951, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15372.rows), (13588, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15373.rows), (13591, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15374.rows), (14415, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15375.rows), (13348, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15376.rows), (9443, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15377.rows), (9925, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15378.rows), (11408, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15379.rows), (10687, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15380.rows), (11395, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15381.rows), (14763, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15382.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15371.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15372.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15373.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15374.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15375.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15376.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15377.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15378.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15379.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15380.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15381.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15382.first_cover

end Group010

namespace Group011

def models : List (Nat × Rows) := [(17416, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15383.rows), (12664, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15384.rows), (6440, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15385.rows), (9731, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15386.rows), (18728, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15387.rows), (15090, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15388.rows), (17408, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15389.rows), (18725, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15390.rows), (18737, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15391.rows), (9680, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15392.rows), (10762, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15393.rows), (13398, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15394.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15383.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15384.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15385.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15386.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15387.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15388.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15389.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15390.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15391.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15392.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15393.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15394.first_cover

end Group011

namespace Group012

def models : List (Nat × Rows) := [(13744, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15395.rows), (13812, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15396.rows), (15781, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15397.rows), (15847, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15398.rows), (17168, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15399.rows), (17439, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15400.rows), (14240, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15401.rows), (14254, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15402.rows), (14291, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15403.rows), (14327, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15404.rows), (17403, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15405.rows), (17404, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15406.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15395.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15396.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15397.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15398.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15399.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15400.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15401.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15402.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15403.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15404.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15405.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15406.first_cover

end Group012

namespace Group013

def models : List (Nat × Rows) := [(18739, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15407.rows), (13980, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15408.rows), (18164, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15409.rows), (6603, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15410.rows), (14413, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15411.rows), (11116, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15412.rows), (11283, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15413.rows), (11124, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15414.rows), (11291, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15415.rows), (4635, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15416.rows), (17336, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15417.rows), (7640, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15418.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15407.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15408.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15409.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15410.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15411.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15412.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15413.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15414.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15415.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15416.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15417.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15418.first_cover

end Group013

namespace Group014

def models : List (Nat × Rows) := [(14454, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15419.rows), (9838, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15420.rows), (9324, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15421.rows), (9584, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15422.rows), (18560, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15423.rows), (13148, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15424.rows), (17481, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15425.rows), (13911, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15426.rows), (17953, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15427.rows), (18054, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15428.rows), (9348, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15429.rows), (2730, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15430.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15419.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15420.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15421.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15422.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15423.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15424.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15425.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15426.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15427.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15428.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15429.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15430.first_cover

end Group014

namespace Group015

def models : List (Nat × Rows) := [(8457, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15431.rows), (13842, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15432.rows), (6499, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15433.rows), (12649, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15434.rows), (17972, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15435.rows), (17681, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15436.rows), (17982, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15437.rows), (9787, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15438.rows), (9641, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15439.rows), (9764, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15440.rows), (14401, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15441.rows), (7157, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15442.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15431.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15432.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15433.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15434.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15435.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15436.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15437.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15438.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15439.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15440.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15441.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15442.first_cover

end Group015

namespace Group016

def models : List (Nat × Rows) := [(10452, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15443.rows), (14447, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15444.rows), (12725, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15445.rows), (14887, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15446.rows), (18019, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15447.rows), (18055, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15448.rows), (9440, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15449.rows), (13347, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15450.rows), (13341, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15451.rows), (14691, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15452.rows), (18533, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15453.rows), (13772, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15454.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15443.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15444.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15445.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15446.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15447.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15448.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15449.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15450.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15451.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15452.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15453.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15454.first_cover

end Group016

namespace Group017

def models : List (Nat × Rows) := [(13909, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15455.rows), (11115, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15456.rows), (11282, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15457.rows), (18240, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15458.rows), (18218, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15459.rows), (18242, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15460.rows), (18213, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15461.rows), (9789, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15462.rows), (9820, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15463.rows), (9920, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15464.rows), (10012, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15465.rows), (9711, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15466.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15455.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15456.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15457.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15458.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15459.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15460.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15461.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15462.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15463.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15464.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15465.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15466.first_cover

end Group017

namespace Group018

def models : List (Nat × Rows) := [(5091, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15467.rows), (9926, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15468.rows), (14034, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15469.rows), (15431, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15470.rows), (15443, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15471.rows), (15459, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15472.rows), (15323, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15473.rows), (15345, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15474.rows), (15388, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15475.rows), (15470, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15476.rows), (16198, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15477.rows), (4827, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15478.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15467.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15468.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15469.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15470.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15471.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15472.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15473.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15474.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15475.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15476.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15477.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15478.first_cover

end Group018

namespace Group019

def models : List (Nat × Rows) := [(10905, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15479.rows), (17742, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15480.rows), (17750, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15481.rows), (10916, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15482.rows), (8591, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15483.rows), (13274, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15484.rows), (8449, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15485.rows), (10485, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15486.rows), (17292, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15487.rows), (13476, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15488.rows), (15871, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15489.rows), (8731, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15490.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15479.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15480.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15481.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15482.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15483.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15484.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15485.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15486.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15487.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15488.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15489.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15490.first_cover

end Group019

namespace Group020

def models : List (Nat × Rows) := [(13748, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15491.rows), (15160, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15492.rows), (17714, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15493.rows), (12341, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15494.rows), (15329, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15495.rows), (17921, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15496.rows), (18010, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15497.rows), (8408, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15498.rows), (8534, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15499.rows), (16377, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15500.rows), (16397, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15501.rows), (16399, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15502.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15491.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15492.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15493.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15494.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15495.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15496.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15497.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15498.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15499.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15500.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15501.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15502.first_cover

end Group020

namespace Group021

def models : List (Nat × Rows) := [(15905, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15503.rows), (9617, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15504.rows), (13465, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15505.rows), (8410, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15506.rows), (8531, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15507.rows), (14876, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15508.rows), (15082, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15509.rows), (15912, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15510.rows), (16362, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15511.rows), (16363, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15512.rows), (4632, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15513.rows), (10405, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15514.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15503.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15504.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15505.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15506.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15507.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15508.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15509.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15510.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15511.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15512.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15513.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15514.first_cover

end Group021

namespace Group022

def models : List (Nat × Rows) := [(15915, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15515.rows), (16401, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15516.rows), (10367, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15517.rows), (10842, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15518.rows), (14294, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15519.rows), (14351, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15520.rows), (14778, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15521.rows), (18121, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15522.rows), (16584, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15523.rows), (9332, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15524.rows), (8456, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15525.rows), (17182, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15526.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15515.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15516.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15517.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15518.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15519.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15520.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15521.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15522.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15523.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15524.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15525.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15526.first_cover

end Group022

namespace Group023

def models : List (Nat × Rows) := [(10497, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15527.rows), (17358, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15528.rows), (17530, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15529.rows), (11393, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15530.rows), (17501, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15531.rows), (13094, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15532.rows), (17284, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15533.rows), (15872, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15534.rows), (12652, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15535.rows), (17523, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15536.rows), (17655, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15537.rows), (16735, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15538.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15527.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15528.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15529.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15530.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15531.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15532.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15533.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15534.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15535.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15536.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15537.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15538.first_cover

end Group023

namespace Group024

def models : List (Nat × Rows) := [(18188, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15539.rows), (18231, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15540.rows), (17692, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15541.rows), (13263, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15542.rows), (13829, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15543.rows), (11863, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15544.rows), (14808, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15545.rows), (16069, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15546.rows), (15945, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15547.rows), (9632, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15548.rows), (2651, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15549.rows), (14365, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15550.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15539.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15540.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15541.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15542.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15543.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15544.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15545.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15546.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15547.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15548.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15549.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15550.first_cover

end Group024

namespace Group025

def models : List (Nat × Rows) := [(18633, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15551.rows), (18644, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15552.rows), (13429, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15553.rows), (13483, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15554.rows), (13487, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15555.rows), (13745, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15556.rows), (13809, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15557.rows), (13814, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15558.rows), (13845, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15559.rows), (14729, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15560.rows), (16477, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15561.rows), (16492, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15562.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15551.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15552.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15553.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15554.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15555.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15556.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15557.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15558.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15559.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15560.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15561.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15562.first_cover

end Group025

namespace Group026

def models : List (Nat × Rows) := [(17931, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15563.rows), (18481, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15564.rows), (14356, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15565.rows), (16534, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15566.rows), (6760, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15567.rows), (7581, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15568.rows), (7743, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15569.rows), (8059, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15570.rows), (8081, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15571.rows), (8085, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15572.rows), (12690, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15573.rows), (12706, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15574.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15563.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15564.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15565.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15566.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15567.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15568.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15569.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15570.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15571.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15572.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15573.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15574.first_cover

end Group026

namespace Group027

def models : List (Nat × Rows) := [(13750, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15575.rows), (13779, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15576.rows), (14069, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15577.rows), (16561, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15578.rows), (17637, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15579.rows), (17662, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15580.rows), (8055, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15581.rows), (12689, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15582.rows), (14418, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15583.rows), (14423, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15584.rows), (10464, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15585.rows), (18593, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15586.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15575.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15576.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15577.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15578.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15579.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15580.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15581.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15582.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15583.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15584.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15585.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15586.first_cover

end Group027

namespace Group028

def models : List (Nat × Rows) := [(12843, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15587.rows), (13782, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15588.rows), (12707, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15589.rows), (12818, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15590.rows), (14009, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15591.rows), (14020, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15592.rows), (12755, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15593.rows), (13919, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15594.rows), (9759, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15595.rows), (9862, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15596.rows), (9611, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15597.rows), (9978, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15598.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15587.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15588.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15589.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15590.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15591.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15592.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15593.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15594.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15595.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15596.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15597.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15598.first_cover

end Group028

namespace Group029

def models : List (Nat × Rows) := [(5709, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15599.rows), (9461, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15600.rows), (7932, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15601.rows), (12646, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15602.rows), (15660, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15603.rows), (9895, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15604.rows), (9809, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15605.rows), (9662, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15606.rows), (7207, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15607.rows), (6545, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15608.rows), (6574, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15609.rows), (8940, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15610.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15599.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15600.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15601.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15602.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15603.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15604.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15605.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15606.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15607.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15608.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15609.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15610.first_cover

end Group029

namespace Group030

def models : List (Nat × Rows) := [(9041, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15611.rows), (9739, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15612.rows), (9848, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15613.rows), (9844, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15614.rows), (13449, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15615.rows), (9134, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15616.rows), (9743, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15617.rows), (13424, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15618.rows), (13440, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15619.rows), (13462, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15620.rows), (9742, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15621.rows), (9761, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15622.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15611.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15612.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15613.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15614.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15615.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15616.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15617.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15618.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15619.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15620.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15621.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15622.first_cover

end Group030

namespace Group031

def models : List (Nat × Rows) := [(13171, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15623.rows), (13305, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15624.rows), (13316, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15625.rows), (14874, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15626.rows), (18559, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15627.rows), (18637, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15628.rows), (17470, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15629.rows), (11334, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15630.rows), (11371, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15631.rows), (13134, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15632.rows), (14803, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15633.rows), (15142, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15634.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15623.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15624.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15625.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15626.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15627.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15628.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15629.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15630.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15631.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15632.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15633.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15634.first_cover

end Group031

namespace Group032

def models : List (Nat × Rows) := [(17722, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15635.rows), (18562, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15636.rows), (10272, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15637.rows), (10495, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15638.rows), (10527, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15639.rows), (10669, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15640.rows), (10685, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15641.rows), (10771, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15642.rows), (14221, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15643.rows), (14239, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15644.rows), (14290, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15645.rows), (14295, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15646.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15635.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15636.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15637.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15638.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15639.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15640.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15641.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15642.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15643.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15644.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15645.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15646.first_cover

end Group032

namespace Group033

def models : List (Nat × Rows) := [(14352, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15647.rows), (14355, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15648.rows), (14594, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15649.rows), (14762, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15650.rows), (14896, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15651.rows), (15632, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15652.rows), (17723, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15653.rows), (18650, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15654.rows), (7007, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15655.rows), (10438, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15656.rows), (11388, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15657.rows), (13773, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15658.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15647.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15648.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15649.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15650.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15651.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15652.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15653.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15654.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15655.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15656.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15657.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15658.first_cover

end Group033

namespace Group034

def models : List (Nat × Rows) := [(17510, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15659.rows), (17542, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15660.rows), (2504, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15661.rows), (11955, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15662.rows), (13587, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15663.rows), (13592, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15664.rows), (14414, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15665.rows), (14417, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15666.rows), (18120, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15667.rows), (18247, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15668.rows), (8646, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15669.rows), (8494, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15670.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15659.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15660.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15661.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15662.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15663.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15664.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15665.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15666.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15667.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15668.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15669.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15670.first_cover

end Group034

namespace Group035

def models : List (Nat × Rows) := [(8652, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15671.rows), (8655, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15672.rows), (12807, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15673.rows), (10351, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15674.rows), (12870, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15675.rows), (10387, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15676.rows), (12990, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15677.rows), (17517, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15678.rows), (13285, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15679.rows), (13302, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15680.rows), (7102, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15681.rows), (7697, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15682.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15671.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15672.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15673.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15674.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15675.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15676.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15677.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15678.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15679.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15680.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15681.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15682.first_cover

end Group035

namespace Group036

def models : List (Nat × Rows) := [(4831, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15683.rows), (7668, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15684.rows), (7679, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15685.rows), (7698, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15686.rows), (7680, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15687.rows), (10477, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15688.rows), (11105, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15689.rows), (11107, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15690.rows), (11272, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15691.rows), (11274, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15692.rows), (11369, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15693.rows), (11416, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15694.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15683.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15684.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15685.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15686.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15687.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15688.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15689.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15690.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15691.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15692.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15693.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15694.first_cover

end Group036

namespace Group037

def models : List (Nat × Rows) := [(18266, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15695.rows), (16315, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15696.rows), (17380, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15697.rows), (17645, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15698.rows), (18504, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15699.rows), (14106, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15700.rows), (13547, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15701.rows), (10353, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15702.rows), (8135, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15703.rows), (10613, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15704.rows), (12320, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15705.rows), (9883, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15706.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15695.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15696.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15697.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15698.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15699.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15700.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15701.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15702.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15703.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15704.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15705.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15706.first_cover

end Group037

namespace Group038

def models : List (Nat × Rows) := [(9623, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15707.rows), (14936, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15708.rows), (12903, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15709.rows), (15410, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15710.rows), (16195, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15711.rows), (16953, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15712.rows), (9999, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15713.rows), (14332, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15714.rows), (16594, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15715.rows), (18718, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15716.rows), (10344, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15717.rows), (17674, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15718.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15707.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15708.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15709.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15710.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15711.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15712.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15713.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15714.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15715.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15716.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15717.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15718.first_cover

end Group038

namespace Group039

def models : List (Nat × Rows) := [(18699, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15719.rows), (9359, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15720.rows), (11353, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15721.rows), (9158, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15722.rows), (8188, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15723.rows), (9160, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15724.rows), (16576, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15725.rows), (15298, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15726.rows), (15303, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15727.rows), (16201, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15728.rows), (14316, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15729.rows), (14398, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15730.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15719.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15720.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15721.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15722.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15723.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15724.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15725.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15726.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15727.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15728.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15729.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15730.first_cover

end Group039

namespace Group040

def models : List (Nat × Rows) := [(14400, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15731.rows), (18640, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15732.rows), (17632, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15733.rows), (14450, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15734.rows), (18653, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15735.rows), (17577, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15736.rows), (8919, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15737.rows), (13423, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15738.rows), (7491, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15739.rows), (7525, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15740.rows), (7869, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15741.rows), (7876, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15742.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15731.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15732.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15733.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15734.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15735.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15736.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15737.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15738.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15739.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15740.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15741.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15742.first_cover

end Group040

namespace Group041

def models : List (Nat × Rows) := [(16084, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15743.rows), (17242, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15744.rows), (14835, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15745.rows), (14907, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15746.rows), (18046, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15747.rows), (7126, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15748.rows), (7334, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15749.rows), (7535, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15750.rows), (7579, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15751.rows), (7852, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15752.rows), (9460, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15753.rows), (12197, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15754.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15743.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15744.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15745.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15746.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15747.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15748.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15749.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15750.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15751.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15752.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15753.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15754.first_cover

end Group041

namespace Group042

def models : List (Nat × Rows) := [(12510, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15755.rows), (12548, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15756.rows), (13062, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15757.rows), (12242, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15758.rows), (17572, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15759.rows), (8470, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15760.rows), (12883, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15761.rows), (6447, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15762.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15755.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15756.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15757.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15758.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15759.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15760.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15761.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart15762.first_cover

end Group042

def models : List (Nat × Rows) := (((((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models)))) ++ (((Group010.models ++ Group011.models) ++ (Group012.models ++ (Group013.models ++ Group014.models))) ++ ((Group015.models ++ (Group016.models ++ Group017.models)) ++ (Group018.models ++ (Group019.models ++ Group020.models))))) ++ ((((Group021.models ++ Group022.models) ++ (Group023.models ++ (Group024.models ++ Group025.models))) ++ ((Group026.models ++ (Group027.models ++ Group028.models)) ++ (Group029.models ++ (Group030.models ++ Group031.models)))) ++ (((Group032.models ++ Group033.models) ++ (Group034.models ++ (Group035.models ++ Group036.models))) ++ ((Group037.models ++ (Group038.models ++ Group039.models)) ++ (Group040.models ++ (Group041.models ++ Group042.models))))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group010.dispositions Group011.dispositions) (DispositionBank.append Group012.dispositions (DispositionBank.append Group013.dispositions Group014.dispositions))) (DispositionBank.append (DispositionBank.append Group015.dispositions (DispositionBank.append Group016.dispositions Group017.dispositions)) (DispositionBank.append Group018.dispositions (DispositionBank.append Group019.dispositions Group020.dispositions))))) (DispositionBank.append (DispositionBank.append (DispositionBank.append (DispositionBank.append Group021.dispositions Group022.dispositions) (DispositionBank.append Group023.dispositions (DispositionBank.append Group024.dispositions Group025.dispositions))) (DispositionBank.append (DispositionBank.append Group026.dispositions (DispositionBank.append Group027.dispositions Group028.dispositions)) (DispositionBank.append Group029.dispositions (DispositionBank.append Group030.dispositions Group031.dispositions)))) (DispositionBank.append (DispositionBank.append (DispositionBank.append Group032.dispositions Group033.dispositions) (DispositionBank.append Group034.dispositions (DispositionBank.append Group035.dispositions Group036.dispositions))) (DispositionBank.append (DispositionBank.append Group037.dispositions (DispositionBank.append Group038.dispositions Group039.dispositions)) (DispositionBank.append Group040.dispositions (DispositionBank.append Group041.dispositions Group042.dispositions))))))

theorem count : models.length = 512 := rfl

#print axioms complete
#print axioms count
end RankedCover15251To15763

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
