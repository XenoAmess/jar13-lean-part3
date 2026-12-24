module

public import FiniteTopologyR865ElevenRoofFourActualSemantics
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17187To17199
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17199To17211
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17211To17223
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17223To17235
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17235To17247
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17247To17259
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17259To17271
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17271To17283
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17283To17295
public import FiniteTopologyR865ElevenOldRoof4OriginalFirstCoversAt17295To17305

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
open Topology ObstructionStructure MaximalCensusReferee
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 120000

namespace RankedCover17187To17305

namespace Group000

def models : List (Nat × Rows) := [(14820, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17187.rows), (15425, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17188.rows), (15417, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17189.rows), (15396, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17190.rows), (6322, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17191.rows), (18603, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17192.rows), (13268, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17193.rows), (9325, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17194.rows), (15745, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17195.rows), (18531, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17196.rows), (18915, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17197.rows), (15279, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17198.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17187.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17188.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17189.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17190.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17191.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17192.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17193.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17194.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17195.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17196.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17197.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17198.first_cover

end Group000

namespace Group001

def models : List (Nat × Rows) := [(14587, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17199.rows), (16579, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17200.rows), (17524, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17201.rows), (10318, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17202.rows), (14718, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17203.rows), (14789, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17204.rows), (14806, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17205.rows), (15643, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17206.rows), (16538, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17207.rows), (10736, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17208.rows), (15630, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17209.rows), (17745, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17210.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17199.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17200.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17201.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17202.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17203.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17204.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17205.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17206.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17207.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17208.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17209.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17210.first_cover

end Group001

namespace Group002

def models : List (Nat × Rows) := [(14499, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17211.rows), (10349, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17212.rows), (10767, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17213.rows), (18767, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17214.rows), (10276, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17215.rows), (10340, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17216.rows), (17461, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17217.rows), (18280, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17218.rows), (16751, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17219.rows), (13172, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17220.rows), (18493, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17221.rows), (13103, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17222.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17211.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17212.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17213.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17214.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17215.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17216.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17217.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17218.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17219.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17220.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17221.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17222.first_cover

end Group002

namespace Group003

def models : List (Nat × Rows) := [(13127, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17223.rows), (9676, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17224.rows), (13110, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17225.rows), (16795, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17226.rows), (17593, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17227.rows), (15655, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17228.rows), (18497, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17229.rows), (14095, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17230.rows), (10682, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17231.rows), (10423, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17232.rows), (14717, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17233.rows), (12358, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17234.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17223.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17224.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17225.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17226.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17227.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17228.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17229.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17230.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17231.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17232.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17233.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17234.first_cover

end Group003

namespace Group004

def models : List (Nat × Rows) := [(12526, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17235.rows), (17797, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17236.rows), (16962, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17237.rows), (16964, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17238.rows), (13545, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17239.rows), (9244, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17240.rows), (9162, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17241.rows), (15156, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17242.rows), (10503, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17243.rows), (11080, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17244.rows), (18960, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17245.rows), (18956, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17246.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17235.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17236.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17237.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17238.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17239.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17240.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17241.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17242.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17243.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17244.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17245.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17246.first_cover

end Group004

namespace Group005

def models : List (Nat × Rows) := [(8866, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17247.rows), (18755, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17248.rows), (15773, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17249.rows), (18417, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17250.rows), (10109, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17251.rows), (10110, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17252.rows), (10161, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17253.rows), (10169, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17254.rows), (10172, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17255.rows), (18622, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17256.rows), (10144, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17257.rows), (10183, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17258.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17247.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17248.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17249.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17250.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17251.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17252.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17253.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17254.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17255.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17256.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17257.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17258.first_cover

end Group005

namespace Group006

def models : List (Nat × Rows) := [(14975, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17259.rows), (16892, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17260.rows), (16727, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17261.rows), (9078, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17262.rows), (16271, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17263.rows), (18578, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17264.rows), (16177, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17265.rows), (18394, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17266.rows), (15657, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17267.rows), (16944, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17268.rows), (18577, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17269.rows), (16688, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17270.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17259.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17260.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17261.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17262.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17263.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17264.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17265.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17266.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17267.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17268.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17269.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17270.first_cover

end Group006

namespace Group007

def models : List (Nat × Rows) := [(15574, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17271.rows), (18506, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17272.rows), (15629, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17273.rows), (10572, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17274.rows), (15454, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17275.rows), (15571, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17276.rows), (16693, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17277.rows), (17626, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17278.rows), (18484, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17279.rows), (14079, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17280.rows), (9089, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17281.rows), (14483, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17282.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17271.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17272.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17273.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17274.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17275.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17276.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17277.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17278.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17279.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17280.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17281.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17282.first_cover

end Group007

namespace Group008

def models : List (Nat × Rows) := [(10214, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17283.rows), (15646, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17284.rows), (15783, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17285.rows), (15852, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17286.rows), (10295, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17287.rows), (18503, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17288.rows), (8110, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17289.rows), (16648, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17290.rows), (17929, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17291.rows), (17955, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17292.rows), (17965, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17293.rows), (17936, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17294.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17283.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17284.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17285.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17286.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17287.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17288.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17289.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17290.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17291.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17292.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17293.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17294.first_cover

end Group008

namespace Group009

def models : List (Nat × Rows) := [(9023, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17295.rows), (16756, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17296.rows), (18380, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17297.rows), (15285, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17298.rows), (12817, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17299.rows), (10761, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17300.rows), (15283, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17301.rows), (15474, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17302.rows), (16934, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17303.rows), (16957, FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17304.rows)]

theorem dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
  rcases listed with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17295.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17296.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17297.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17298.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17299.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17300.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17301.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17302.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17303.first_cover
  · rw [hit.2]
    exact .firstCover FiniteTopology.R865ElevenArchivedFirstCovers.Roof4OldChart17304.first_cover

end Group009

def models : List (Nat × Rows) := (((Group000.models ++ Group001.models) ++ (Group002.models ++ (Group003.models ++ Group004.models))) ++ ((Group005.models ++ Group006.models) ++ (Group007.models ++ (Group008.models ++ Group009.models))))

theorem complete : DispositionBank.{u} models :=
  (DispositionBank.append (DispositionBank.append (DispositionBank.append Group000.dispositions Group001.dispositions) (DispositionBank.append Group002.dispositions (DispositionBank.append Group003.dispositions Group004.dispositions))) (DispositionBank.append (DispositionBank.append Group005.dispositions Group006.dispositions) (DispositionBank.append Group007.dispositions (DispositionBank.append Group008.dispositions Group009.dispositions))))

theorem count : models.length = 118 := rfl

#print axioms complete
#print axioms count
end RankedCover17187To17305

end FiniteTopology.R865OriginalElevenRoofFour.OriginalBaseReduction
